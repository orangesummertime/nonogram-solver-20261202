# Nonogram solver

A nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty: one program answers a whole set of paint-by-numbers puzzles.

It solves each line exactly by forward/backward dynamic programming over the block placements, iterates that to a fixed point, probes the most constrained line cell by cell (a value that contradicts is ruled out), and searches the rest depth-first. The search is budgeted by counted work, never by the wall clock, so two runs write the same bytes.

Run: `node main.ts` (reads `$MAKEFUN_INPUT_DIR`, writes `$MAKEFUN_OUTPUT_DIR`).
