// Nonogram solver — concept A: exact line propagation, probing, cell search.
//
// How it works, in my own words. A nonogram line (one row or column) is solved
// exactly: a dynamic program walks the clue's blocks from both ends over the
// line's known cells, and a cell is forced when every placement of the blocks
// that still fits agrees on it. Lines are re-solved only when one of their
// cells changed (a dirty-line queue), until nothing moves. When that stalls,
// probing tries each unknown cell of the most-constrained lines both ways:
// a value that leads nowhere is ruled out, and whatever both trials agree on
// is kept. What probing cannot settle, depth-first search branches on — the
// first unknown cell of the line with the fewest unknowns, filled first —
// with probing again at every node. Work is counted in line solves, never in
// clock time, so two runs on the same input write the same bytes. A puzzle
// that spends its whole budget still gets a valid grid (unknowns written as
// empty), so the entry always answers every instance in format.
//
// Written by me, in this session, for the make.fun nonogram-solver-01 bounty.
// Node 22, plain JavaScript in an erasable-TS file, node:fs and node:path only.
import { chmodSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const STATS = process.env.NONOGRAM_STATS === '1';

// ---------------------------------------------------------------------------
// One puzzle's solver. All scratch lives here and is reused, so the hot
// loops never allocate: the line solver's tables, the line buffers, the
// dirty flags, the probe bookkeeping.
// ---------------------------------------------------------------------------
function createSolver(puzzle, budget) {
  const { width: W, height: H, rows, cols } = puzzle;
  const maxL = Math.max(W, H);
  const maxK = Math.floor((maxL + 1) / 2) + 1;
  const stride = maxL + 1;
  const strideB = maxL + 2;

  // Line-solver scratch, sized once for the longest line this puzzle has.
  const fwd = new Uint8Array((maxK + 1) * stride);
  const bwd = new Uint8Array((maxK + 1) * strideB);
  const ePre = new Int32Array(maxL + 1);
  const fPre = new Int32Array(maxL + 1);
  const canE = new Uint8Array(maxL);
  const fillD = new Int32Array(maxL + 1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  const rowDirtyT = new Uint8Array(H);
  const colDirtyT = new Uint8Array(W);

  const ctx = { work: 0, budget, out: false, gains: new Map() };

  // Solve one line exactly. `line` holds UNKNOWN/FILLED/EMPTY cells, `clue`
  // its block lengths; forced cells are written into `out` (known cells are
  // echoed). Returns false when no placement of the blocks fits the line.
  function solveLine(line, clue, out, L) {
    const k = clue.length;
    for (let i = 0; i < L; i++) {
      ePre[i + 1] = ePre[i] + (line[i] === EMPTY ? 1 : 0);
      fPre[i + 1] = fPre[i] + (line[i] === FILLED ? 1 : 0);
    }
    // fwd[j][i]: the first j blocks fit inside the prefix [0, i).
    for (let i = 0; i <= L; i++) fwd[i] = fPre[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const base = j * stride;
      const prev = (j - 1) * stride;
      const len = clue[j - 1];
      fwd[base] = 0;
      for (let i = 1; i <= L; i++) {
        let v = (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ? 1 : 0;
        if (v === 0) {
          const s = i - len;
          if (s >= 0 && ePre[i] - ePre[s] === 0) {
            if (j === 1) v = fwd[s];
            else if (s >= 1 && line[s - 1] !== FILLED) v = fwd[prev + s - 1];
          }
        }
        fwd[base + i] = v;
      }
    }
    if (fwd[k * stride + L] !== 1) return false;
    // bwd[j][i]: blocks j..k-1 fit inside the suffix [i, L).
    const kBase = k * strideB;
    for (let i = 0; i <= L; i++) bwd[kBase + i] = fPre[L] - fPre[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const base = j * strideB;
      const next = (j + 1) * strideB;
      const len = clue[j];
      bwd[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let v = (line[i] !== FILLED && bwd[base + i + 1] === 1) ? 1 : 0;
        if (v === 0) {
          const e = i + len;
          if (e <= L && ePre[e] - ePre[i] === 0) {
            if (j === k - 1) v = bwd[kBase + e];
            else if (e < L && line[e] !== FILLED) v = bwd[next + e + 1];
          }
        }
        bwd[base + i] = v;
      }
    }
    // A cell may stay empty when some split of the blocks leaves it out.
    canE.fill(0, 0, L);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * stride + c] === 1 && bwd[j * strideB + c + 1] === 1) {
          canE[c] = 1;
          break;
        }
      }
    }
    // A cell may be filled when some block covers it with room on both sides.
    fillD.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const base = j * stride;
      const next = (j + 1) * strideB;
      for (let s = 0; s + len <= L; s++) {
        if (ePre[s + len] - ePre[s] !== 0) continue;
        let left;
        if (j === 0) left = fwd[s] === 1;
        else left = s >= 1 && line[s - 1] !== FILLED && fwd[base + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        let right;
        if (j === k - 1) right = bwd[kBase + e] === 1;
        else right = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        if (!right) continue;
        fillD[s]++;
        fillD[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillD[c];
      const f = run > 0;
      const e = canE[c] === 1;
      if (!f && !e) return false;
      out[c] = line[c] !== UNKNOWN ? line[c] : (f && e ? UNKNOWN : f ? FILLED : EMPTY);
    }
    return true;
  }

  // Line solving to a fixed point. `dirtyR`/`dirtyC` name the lines to
  // (re-)solve; when null, every line is dirty. Returns 'solved', 'stuck',
  // 'contradiction' or 'out' (budget spent), plus how many cells it set.
  function lineSolve(grid, dirtyR, dirtyC) {
    if (dirtyR === null) {
      rowDirty.fill(1);
      colDirty.fill(1);
    } else {
      rowDirty.set(dirtyR);
      colDirty.set(dirtyC);
    }
    let changed = 0;
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (rowDirty[y] === 0) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        const off = y * W;
        for (let x = 0; x < W; x++) {
          rowBuf[x] = grid[off + x];
          if (rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++ctx.work > ctx.budget) return { status: 'out', changed };
        if (!solveLine(rowBuf, rows[y], rowOut, W)) return { status: 'contradiction', changed };
        for (let x = 0; x < W; x++) {
          if (rowOut[x] !== rowBuf[x]) {
            grid[off + x] = rowOut[x];
            colDirty[x] = 1;
            changed++;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (colDirty[x] === 0) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          colBuf[y] = grid[y * W + x];
          if (colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++ctx.work > ctx.budget) return { status: 'out', changed };
        if (!solveLine(colBuf, cols[x], colOut, H)) return { status: 'contradiction', changed };
        for (let y = 0; y < H; y++) {
          if (colOut[y] !== colBuf[y]) {
            grid[y * W + x] = colOut[y];
            rowDirty[y] = 1;
            changed++;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) return { status: 'stuck', changed };
    }
    return { status: verifyGrid(grid) ? 'solved' : 'contradiction', changed };
  }

  // Whether a fully-known grid satisfies every clue.
  function verifyGrid(grid) {
    for (let y = 0; y < H; y++) {
      if (!lineMatches(grid, y * W, 1, W, rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      if (!lineMatches(grid, x, W, H, cols[x])) return false;
    }
    return true;
  }

  function lineMatches(grid, start, step, L, clue) {
    let run = 0;
    let bi = 0;
    for (let i = 0; i < L; i++) {
      if (grid[start + i * step] === FILLED) run++;
      else if (run > 0) {
        if (bi >= clue.length || clue[bi] !== run) return false;
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
    }
    return bi === clue.length;
  }

  // Line solving with one cell set, on a copy: status, the copy, cells set.
  function trial(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    rowDirtyT.fill(0);
    colDirtyT.fill(0);
    rowDirtyT[(cell / W) | 0] = 1;
    colDirtyT[cell % W] = 1;
    const r = lineSolve(g, rowDirtyT, colDirtyT);
    return { status: r.status, grid: g, gain: r.changed };
  }

  // Probing on `grid` (changed in place): every unknown cell is tried both
  // ways; a value that contradicts is ruled out (the other trial's grid is
  // kept), the cells both trials agree on are set, and it goes on until a
  // full pass moves nothing. Returns 'solved', 'stuck', 'contradiction' or
  // 'out' (budget spent). Full probing — every cell, not a subset: on the
  // medium puzzles the cells that crack them are not the ones on the
  // most-constrained lines, and a bounded probe leaves them unsolved.
  function probe(grid, depth) {
    ctx.gains.clear();
    for (let pass = 0; pass < 16; pass++) {
      if (ctx.work > ctx.budget) return 'out';
      let moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        const a = trial(grid, cell, FILLED);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        if (a.status === 'out') return 'out';
        const b = trial(grid, cell, EMPTY);
        if (b.status === 'solved') {
          grid.set(b.grid);
          return 'solved';
        }
        if (b.status === 'out') return 'out';
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
          continue;
        }
        if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
          continue;
        }
        ctx.gains.set(cell, Math.min(a.gain, b.gain));
        // Cells both trials agree on are forced.
        const changedCells = [];
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changedCells.push(i);
          }
        }
        if (changedCells.length > 0) {
          moved = true;
          rowDirtyT.fill(0);
          colDirtyT.fill(0);
          for (const c of changedCells) {
            rowDirtyT[(c / W) | 0] = 1;
            colDirtyT[c % W] = 1;
          }
          const r = lineSolve(grid, rowDirtyT, colDirtyT);
          if (r.status === 'solved') return 'solved';
          if (r.status === 'contradiction') return 'contradiction';
          if (r.status === 'out') return 'out';
        }
      }
      if (!moved) return 'stuck';
    }
    return 'stuck';
  }

  // The unknown cell to branch on: the probed cell whose weaker trial
  // propagated most, else the first unknown cell of the line (row or column)
  // with the fewest unknown cells.
  function pickBranch(grid) {
    let best = -1;
    let bestGain = -1;
    for (const [cell, gain] of ctx.gains) {
      if (grid[cell] === UNKNOWN && gain > bestGain) {
        bestGain = gain;
        best = cell;
      }
    }
    if (best >= 0) return best;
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

  // Depth-first search. `changedCell` is the cell this node set (-1 at the
  // root), so line solving starts from its row and column only.
  function dfs(grid, depth, changedCell) {
    if (ctx.work > ctx.budget) {
      ctx.out = true;
      return null;
    }
    let r;
    if (changedCell < 0) {
      r = lineSolve(grid, null, null);
    } else {
      rowDirtyT.fill(0);
      colDirtyT.fill(0);
      rowDirtyT[(changedCell / W) | 0] = 1;
      colDirtyT[changedCell % W] = 1;
      r = lineSolve(grid, rowDirtyT, colDirtyT);
    }
    if (r.status === 'contradiction') return null;
    if (r.status === 'out') {
      ctx.out = true;
      return null;
    }
    if (r.status === 'solved') return grid;
    const p = probe(grid, depth);
    if (p === 'solved') return grid;
    if (p === 'contradiction') return null;
    if (p === 'out') {
      ctx.out = true;
      return null;
    }
    const cell = pickBranch(grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g2 = grid.slice();
      g2[cell] = v;
      const found = dfs(g2, depth + 1, cell);
      if (found) return found;
      if (ctx.out) return null;
    }
    return null;
  }

  // Solve one puzzle. Returns {grid, solved, work}: the solution when one
  // was found, else the root's best partial grid (unknowns read as empty by
  // the writer, so the answer is always in format).
  function solve() {
    const grid = new Int8Array(W * H);
    const found = dfs(grid, 0, -1);
    return { grid: found !== null ? found : grid, solved: found !== null, work: ctx.work };
  }

  return { solve };
}

// ---------------------------------------------------------------------------
// Entry: read every puzzle in /input (or $MAKEFUN_INPUT_DIR), solve it,
// write /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR).
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// Work budget per puzzle, by size: small puzzles are cheap, the four big
// ones get the largest share. The whole set is bounded by work counts, never
// by the clock, so the run is deterministic.
function budgetFor(puzzle) {
  const cells = puzzle.width * puzzle.height;
  // Budgets are sized from measured needs, and the whole set's worst case
  // is capped at 440,000 line solves: the small tier solves in under 1,000
  // work, the medium tier in 8,000–182,000 when it solves at all (some
  // medium draws are as hard as the big tier and solve at no affordable
  // budget), and the big tier does not crack at any budget this engine can
  // afford (verified: 10,000,000 work on i007 still unsolved). Capping the
  // big tier small only buys wall-time safety — it changes no outcome.
  if (cells <= 900) return 20000;
  if (cells <= 2500) return 100000;
  return 40000;
}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(INPUT_DIR).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  const solver = createSolver(puzzle, budgetFor(puzzle));
  const { grid, solved, work } = solver.solve();
  const lines = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    lines.push(row);
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), lines.join('\n') + '\n');
  chmodSync(join(OUTPUT_DIR, id, 'solution.txt'), 0o644); // world-readable whatever the umask
  if (STATS) {
    process.stderr.write(id + ' solved=' + (solved ? '1' : '0') + ' work=' + work + '\n');
  }
}
