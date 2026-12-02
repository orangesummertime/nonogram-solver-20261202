// Nonogram solver for make.fun's nonogram-solver-01-run-20261202.
// One program answers a whole set: node /bot/main.ts reads every
// /input/<id>/puzzle.txt and writes /output/<id>/solution.txt.
//
// Method: exact line solving by forward/backward dynamic programming
// (every placement of a line's blocks consistent with the cells known so
// far is weighed, and only the cells they all agree on are set), iterated
// to a fixed point, plus probing (each unknown cell tried both ways; a
// value that contradicts is ruled out, and whatever both trials agree on
// is kept) and depth-first search over the remaining cells. Everything is
// budgeted by counted work (line solves), never by the wall clock, so two
// executions of the same input write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Work budget. One unit is one line solve. The whole set must finish inside
// the 60 s wall on one CPU, and the two executions must agree byte for byte,
// so the search is cut off by counted work, never by the clock.
// ---------------------------------------------------------------------------
let workUsed = 0;
let workLimit = 0;

function outOfWork(): boolean {
  return workUsed > workLimit;
}

// ---------------------------------------------------------------------------
// One line solved exactly. `line` holds UNKNOWN/FILLED/EMPTY cells, `clue`
// the block lengths. Writes the cells every consistent placement agrees on
// into `out` and returns true, or false when no placement fits.
// ---------------------------------------------------------------------------
function solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
  const L = line.length;
  const k = clue.length;
  // Prefix counts of FILLED / EMPTY cells, for O(1) range tests.
  const filledBefore = new Int32Array(L + 1);
  const emptyBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const hasFilled = (a: number, b: number): boolean => filledBefore[b] - filledBefore[a] > 0;
  const hasEmpty = (a: number, b: number): boolean => emptyBefore[b] - emptyBefore[a] > 0;
  // fwd[j][i]: blocks 0..j-1 fit in the first i cells. bwd[j][i]: blocks
  // j..k-1 fit in cells i..L-1.
  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = hasFilled(0, i) ? 0 : 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    for (let i = 1; i <= L; i++) {
      let ok = line[i - 1] !== FILLED && fwd[j * W1 + i - 1] === 1;
      const s = i - len;
      if (!ok && s >= 0 && !hasEmpty(s, i)) {
        ok =
          j === 1
            ? fwd[s] === 1
            : s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = hasFilled(i, L) ? 0 : 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && !hasEmpty(i, e)) {
        ok =
          j === k - 1
            ? bwd[k * W2 + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  // canEmpty[c]: some placement leaves c empty. fillMark marks, by a
  // difference array, the cells some placement fills.
  const canEmpty = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  const fillMark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= L; s++) {
      if (hasEmpty(s, s + len)) continue;
      const left =
        j === 0
          ? fwd[s] === 1
          : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1
          ? bwd[k * W2 + e] === 1
          : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c]!;
    const canFill = run > 0;
    const empty = canEmpty[c] === 1;
    if (!canFill && !empty) return false;
    out[c] = canFill && empty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Puzzle and propagation
// ---------------------------------------------------------------------------
interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const parse = (s: string): number[] =>
    s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number);
  return {
    width: width!,
    height: height!,
    rows: lines.slice(1, 1 + height!).map(parse),
    cols: lines.slice(1 + height!, 1 + height! + width!).map(parse),
  };
}

function verify(puzzle: Puzzle, grid: Int8Array): boolean {
  const { width: W, height: H } = puzzle;
  const clueOf = (cells: ArrayLike<number>): number[] => {
    const out: number[] = [];
    let run = 0;
    for (let i = 0; i < cells.length; i++) {
      if (cells[i] === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), puzzle.rows[y]!)) return false;
  }
  for (let x = 0; x < W; x++) {
    const col: number[] = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]!);
    if (!same(clueOf(col), puzzle.cols[x]!)) return false;
  }
  return true;
}

type Status = 'solved' | 'stuck' | 'contradiction';

// Line solving to a fixed point, in place. Only the dirty lines are
// re-solved; a line that changes marks its crossing lines dirty.
function propagate(
  puzzle: Puzzle,
  grid: Int8Array,
  dirtyRows: Uint8Array | null,
  dirtyCols: Uint8Array | null,
): Status {
  const { width: W, height: H } = puzzle;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x]!;
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++workUsed > workLimit) return 'stuck';
      if (!solveLine(rowBuf, puzzle.rows[y]!, rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x]!;
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x]!;
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++workUsed > workLimit) return 'stuck';
      if (!solveLine(colBuf, puzzle.cols[x]!, colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y]!;
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) return 'stuck';
  }
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

// One cell tried both ways on a copy: the copy and its status. Only the
// cell's row and column start dirty, so the trial is cheap at first.
function trial(
  puzzle: Puzzle,
  grid: Int8Array,
  cell: number,
  value: number,
): { grid: Int8Array; status: Status } {
  const { width: W, height: H } = puzzle;
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[((cell / W) | 0)] = 1;
  dc[cell % W] = 1;
  return { grid: g, status: propagate(puzzle, g, dr, dc) };
}

// Probing: line solving, then every unknown cell tried both ways. A value
// that contradicts is ruled out (the other is set, together with everything
// that trial settled); cells both trials agree on are set. Passes repeat
// until a full pass moves nothing. Returns 'solved' | 'stuck' |
// 'contradiction'.
function focusedProbe(puzzle: Puzzle, grid: Int8Array): Status {
  let status = propagate(puzzle, grid, null, null);
  if (status !== 'stuck' || outOfWork()) return status;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (outOfWork()) return 'stuck';
      const a = trial(puzzle, grid, cell, FILLED);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(puzzle, grid, cell, EMPTY);
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return 'contradiction';
      }
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i]!;
            changed = true;
          }
        }
        if (changed) {
          const r = propagate(puzzle, grid, null, null);
          if (r !== 'stuck') return r;
        }
      }
      if (changed) moved = true;
      if (outOfWork()) return 'stuck';
    }
  }
  return 'stuck';
}

// The unknown cell to branch on: the first unknown cell of the line with
// the fewest unknown cells.
function branchCell(puzzle: Puzzle, grid: Int8Array): number {
  const { width: W, height: H } = puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// Depth-first search for one solution. Depth is guarded: a very deep tree
// is abandoned as out of work rather than risking the call stack.
function search(puzzle: Puzzle, grid: Int8Array, depth: number): boolean {
  if (outOfWork() || depth > 1200) return false;
  const status = focusedProbe(puzzle, grid);
  if (status === 'solved') return true;
  if (status === 'contradiction' || outOfWork()) return false;
  const cell = branchCell(puzzle, grid);
  if (cell < 0) return false;
  for (const value of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = value;
    if (search(puzzle, g, depth + 1)) {
      grid.set(g);
      return true;
    }
    if (outOfWork()) return false;
  }
  return false;
}

// ---------------------------------------------------------------------------
// Driver: one run over the whole set, in id order, inside one work budget.
// An unsolved puzzle is answered with its partial grid, unknowns empty: a
// valid answer in the stated format, worth no points but keeping the entry
// well formed.
// ---------------------------------------------------------------------------
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Total work for the set, and the most any one puzzle may spend. Calibrated
// so a run stays well inside the 60 s wall on one CPU.
const TOTAL_WORK = 400000;
const PER_PUZZLE_WORK = 100000;

workLimit = TOTAL_WORK;
const ids = readdirSync(INPUT).sort();
for (const id of ids) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const startWork = workUsed;
  const savedLimit = workLimit;
  workLimit = Math.min(savedLimit, startWork + PER_PUZZLE_WORK);
  const solved = search(puzzle, grid, 0);
  workLimit = savedLimit;
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`${id}: solved=${solved} work=${workUsed - startWork}`);
  }
  const rows: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let line = '';
    for (let x = 0; x < puzzle.width; x++) {
      line += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    rows.push(line);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), rows.join('\n') + '\n');
}
