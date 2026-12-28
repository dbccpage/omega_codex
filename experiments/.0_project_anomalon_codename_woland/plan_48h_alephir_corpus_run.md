# Project Anomalon — 48-Hour Sprint: AlephIR Working + Full Corpus Run

**Status:** Plan, written 2026-12-27 (Jeremy Carroll). Not executed.
**Window:** Sun 2026-12-27 22:14 EST → Tue 2026-12-29 ~22:14 EST (48 hours, hard).
**Correction of record:** This sprint replaces the earlier two-week framing for the
corpus run. The ~200,000 files are NOT spread over two weeks and NOT run on
Jan 2–3. The run happens within 48 hours, and AlephIR working properly is part of
that same 48 hours.

## Starting state (verified at live main `0e3066fb`, 2026-12-27 evening)

- EPIC000 A1–A5 complete; final phase A5 is PR #1768, merged by Jeremy
  2026-12-27. Its repair-pass test runs remain UNVERIFIED — waived by Jeremy.
- EPIC001 is ON HOLD by Jeremy's word. Not started; not part of this sprint.
- `paper_foundation.md` (PR #1776, from the main-chat consolidation commission)
  is open/unmerged, merge Jeremy's. This sprint does not wait on it.
- Corpus location, per Jeremy: `fm/lean/Math` in this repo. Top level alone
  censused at 517 entries (files plus Mathlib-shaped subtrees: Algebra,
  Analysis, AlgebraicGeometry, Algorithms, …). The recursive total is the
  sprint's first census, not an assumption.

## The sprint

### Hours 0–2 — Census and pin

- Recursive census of `fm/lean/Math`: exact file count, sizes, Mathlib-import
  share.
- Pin main.
- Inventory what AlephIR tooling actually exists today across `src/alephir`,
  `omega_engine/alephir`, and `fm/lean/AlephIR`, and state plainly what runs
  and what doesn't. No assuming the pipeline works.

### Hours 0–6, parallel — Make AlephIR run end-to-end

- First on a small slice (~100 files): classify → decompose →
  reconstruct-or-obstruction, with receipts reconciling.
- Every blocker hit gets fixed in this window, one PR per fix. This is where
  "works properly" is earned.

### Hours 6–12 — Scale test

- 1,000 → 10,000 files.
- Measure real throughput and failure classes; that measurement sets the batch
  size for the full run.
- If throughput says the full corpus does not fit in the remaining hours, that
  is reported at Hour 12 with numbers, not at Hour 47.

### Hours 12–36 — Full run

- All of `fm/lean/Math` in batches, per-batch receipts, running reconciliation:
  in = reconstructed + obstructed + failed. Nothing silently dropped.
- Failures emit explicit obstructions, per the standing design
  (classification < decomposition < reconstruction; failures are obstructions,
  not discards).

### Hours 36–44 — Ledger and digest

- Consolidated obstruction ledger.
- The two-page research digest drafted from the run's own numbers, with what
  it does not establish stated on it.

### Hours 44–48 — Land it

- Digest + ledger as one PR.
- `paper_foundation.md` updated with the run evidence.
- Final report: what AlephIR proved, what it obstructed on, what is left.

## After the sprint

The remaining items from the broader plan — Omega Engine construction check
(OEOS → Moscow → Woland as one engine with gates/seats, operads wired in) and
Anomalon.com deployment (static presentation: foundation summary, the two-page
digest, per-component status with evidence class, receipt index; no LLM in the
system itself) — sequence AFTER the sprint, on top of a working AlephIR and a
completed run, not in front of them. EPIC001 stays on hold until Jeremy says
otherwise.

## Fences (standing, non-negotiable)

- Lean 4 core only: no `sorry`, `axiom`, or `admit`.
- Aleph independent of Mathlib directly and transitively.
- Exact integers/rationals for finite-core computations; never floats.
- No LLM inside the system itself; LLMs only as proposal engines.
- No shims.
- One PR per phase/slice, reproducible evidence, explicit failure reporting.
  No completion claims from lint or zero-test runs.
- Deletions and completions are executed and read back, never ledger-only.
- Merges stay Jeremy's unless he says otherwise.
