# SG0 consolidation: next sprint

Status at PR #1946 head `8450f4bd`: the Regge Walk report says all 30
rounds completed. The SG0 consolidation has **not** been completed. This
handoff is the only SG0 change in its commit; the exploratory replay code and
restored files from the prior workspace session were not committed.

## Preserve the evidence first

- Work only in `experiments/sg0`. Follow the repository rule against deleting
  existing files and preserve the provenance of retired drivers. Do not edit
  existing prompts, receipts, raw responses, generations, proof status, or
  historical costs. Do not execute model-generated Python, compile Lean, or
  make paid model calls.
- The final report says the truncated first RW-007 attempt is preserved, but
  its four files are absent from the current tree. Their exact bytes are in
  commit `34f809fa0d472b90378c99786d8dd29644c44ff4` under
  `experiments/sg0/research_logs/regge_walk/rounds/RW-007_length_truncated_run1/`.
  Restore them without alteration and account for that failed attempt. At the
  earlier inspection, all other RW-001 through RW-016 files matched the moved
  files at the PR head by Git blob hash.
- RW-028 and RW-029 `response.md` differ from the corresponding raw response
  at the opening Markdown heading. Their parsed RECORDs and reported costs
  matched during inspection. Preserve both versions and surface the discrepancy
  in replay; do not silently rewrite either.
- Keep `regge_walk_qm_gr/PonzanoRegge.py` and `walk2.py` unchanged. Their
  SHA-256 hashes are respectively
  `f536c71b46e13005216674a9010c088d51ac0ac7edeb48be8aabda9b1fa2f369` and
  `a6fa22a301bc44b3aa8aa9049aee23ee762c44639fec70527bab945b4fc746b9`.

## Implement the consolidation

1. Inventory every tracked Python file at the then-current PR head. Preserve
   `run.py`, `nse.py`, `woland.py`, and `verify.py`, including the existing DDC
   and Prime imports; do not copy those implementations into SG0.
2. Consolidate the shared behavior of `abc_local.py`, `regge_walk/run_walk.py`,
   `regge_walk/antibody_ledger_group_notation.py`, and the `screen.py`,
   `next_prompts.py`, `next_screen.py`, `bound_screen.py`, and `replay.py`
   drivers into a compact `experiments.py`. Preserve autonomous walk, A/B/C
   operad and antibody comparison, prompt compression and binding,
   executable operad evaluation, typed refusal, and credential-free replay.
   Represent variants as policies over shared operations and expose them via
   `run.py` while retaining its existing CLI. Retire drivers only after their
   behavior is covered and preserve historical source revisions.
3. Share execution and accounting with explicit retry, budget, and stop
   policies. Preserve one-call/no-retry experiments. Paid transport must remain
   fail-closed until the canonical relay and liability contract are available;
   do not reintroduce direct paid HTTP fallback. Account for failed, truncated,
   and refused calls; an absent cost is unknown, never zero. Replace assertions
   enforcing budgets or integrity with explicit checks.
4. Recompute A/B/C answers from raw replies during replay, retaining parser
   versions and historical reported outcomes. The first cycle reported
   `MALFORMED`; the current parser reads its raw answer as `[0, 1, 6]` and
   verifies it. Do not overwrite the reported result.
5. Remove hardcoded walk resume positions. Derive and validate continuation
   from recorded state, validate parent and round identity and required RECORD
   fields before advancing, and create output exclusively so existing evidence
   cannot be overwritten. Replay all Regge screens, including typed refusals.
6. Move the small experimental regression suites into `test_offline.py`,
   retain `test_sg.py`, preserve behavioral coverage, and add the necessary
   regressions for the defects above. Update the SG0 README with architecture,
   CLI commands, results and limitations, remaining obligations, and a mapping
   from consolidated modules to historical sources.

## Verify and close out

- Run the finite-only offline suite, replay every committed NSE verification
  receipt and all A/B/C and Regge Walk receipts, and run the existing exact
  Ponzano–Regge and independent SymPy checks. Do not execute model-generated
  Python or compile Lean. The extended pytest suite's autouse fixture may run a
  Lean self-test; arrange a finite-only invocation that respects this limit.
- Baseline at `aaa25cf8`: 19 tracked Python files, 2,646 production lines and
  760 test lines. The unmodified finite-only suite passed 17 tests, the three
  existing small Regge suites passed six tests, and the NSE review re-ran three
  stored receipts without differences. The exact reference reported 13
  equilateral and 100 mixed cases, with 169 individual equilateral values and
  100 mixed amplitudes matching SymPy. These are baseline results, not tests of
  a completed refactor. `pytest` was unavailable in that environment.
- Report before/after Python and production/test line counts, test and replay
  results, preserved evidence, and unresolved issues. Commit and push the
  scoped refactor to PR #1946; stop for review and do not merge.
