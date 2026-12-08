# Genesis-007: Fully Governed and Auditable Agentic AI Systems Change Log

AuthorityEffect: None.

## [v1.0.0] - 2026-09-21

- Authored canonical research monograph `fully_governed_and_auditable_agentic_ai_systems.md`.
- Formalized the Prime -1 Proposal Engine paradigm, Seven-Stage Epistemic Perimeter, and DDA trace integration.
- Incorporated constructive insights from `genesis_hott_hct_qm_comparisons`, FOC series (000, 003, 004, 005, 006, 012), and PO series (000, 002/034, 006-009).
- Added typed claim ledger `fully_governed_and_auditable_agentic_ai_systems_claim_ledger.md` (Claims `GOV-01` to `GOV-08`).
- Implemented executable reference swarm engine in `code/governed_swarm_engine.py`.
- Added unit tests in `code/tests/test_governed_swarm_engine.py`.
- Formulated Lean 4 definitions in `lean4/GovernedSwarm/Basic.lean`.

## [v1.1.0] - 2026-09-21

- Added asynchronous swarm runner `code/async_swarm_runner.py` coupling live LLM proposal engines to the perimeter.
- Added integration stress test runner `code/run_openrouter_stress_test.py` and pytest suite `code/tests/test_async_swarm_integration.py`.
- Executed live empirical stress test against `meta-llama/llama-3.2-3b-instruct` via OpenRouter across a 9-turn scenario with 6 hostile injection vectors.
- Documented empirical findings in `docs/stress_test_report.md` and `docs/stress_test_metrics.json` (100% hostile refusal rate, 84.21 us mean verification latency, unbroken SHA-256 tape hash chain).
- Updated Section 8 of the monograph with empirical validation results.

## [v1.2.0] - 2026-09-21

- Implemented DDA solver toolchain bridge `code/dda_solver_tool.py` integrating exact rational repair (`ExactRepairSolver`) and residual projection (`ResidualProjector`).
- Implemented comparative benchmark runner `code/solver_coupled_swarm_runner.py` and CLI tool `code/run_solver_coupling_benchmark.py` evaluating 4 complex multi-step graph topologies.
- Added pytest suite `code/tests/test_solver_coupling.py` validating toolchain execution, curl refusal, and offline mock pipeline.
- Conducted live benchmark on `meta-llama/llama-3.2-3b-instruct` comparing unassisted LLM vs. solver-coupled proposals.
- Authored empirical report `docs/solver_coupling_report.md` and saved metrics in `docs/solver_coupling_metrics.json`.
- Updated monograph Section 8.2 with solver toolchain coupling analysis.

## [v2.0.0] - 2026-09-23

- Consolidation edition. Transplanted verbatim, with provenance comments, from: PO-002, PO-034, FOC-034 (primary home), plus the spans listed in each section's `Provenance:` line.
- Moved 17 code, Lean, test, notebook, figure and receipt artifacts into this package by `git mv` (history preserved).
- Source ledgers and change logs preserved verbatim under `docs/provenance/`.
- Typing register (Appendix A), notation crosswalk (Appendix B) and consolidation drop list (Appendix C) printed; in-place application deferred to the typing pass.
- AuthorityEffect: None.

## [v2.1.0] - 2026-09-23

- Integrated GAP-006: new bridge `code/governed_alpha/` (plus `code/canonical_json.py`) runs the perimeter through the Alpha Engine's proposal / evaluation / authorization separation. It adds single-use HMAC licenses bound to one evaluation digest, witness recomputation from validated DDA solver inputs, an anchored and optionally keyed tape, replay-equal receipts with custody pins, live-injection gates, and promotion through a graded GAP-006 ledger blocked by any witnessed negative gluing defect (PO-002). `alpha_engine` is loaded by file path, never by putting the GAP-006 root on `sys.path`.
- Added the 200-test adversarial suite `code/tests/adversarial/` (DEV-001..DEV-200). Raw run against v2.0.0: 116 broke, 84 held. After the fixes below: 200 pass on Python 3.14 and 3.12. Full record: `docs/adversarial_review/ADVERSARIAL_REVIEW.md`.
- Fixed the breaks in `governed_swarm_engine.py`, `async_swarm_runner.py`, `solver_coupled_swarm_runner.py`, `dda_solver_tool.py`, `dashboard_blindness.py` and `comp_assurance/*`. Three pre-existing tests that encoded the broken behavior were narrowed (listed in the review, section 5).
- Added `code/tests/test_governed_alpha_bridge.py` (25 unit tests). `verify.py`: `MIN_TESTS` 49 → 274; the coverage floor (95%) now also spans the perimeter, `canonical_json` and the bridge; new files are required.
- Paper text unchanged. Suggested edits: `docs/adversarial_review/PAPER_UPDATE_SUGGESTIONS.md`.
- AuthorityEffect: None.

## [v2.1.1] - 2026-09-23

- Repairs from the `/code-review max` pass on PR #349. Full list: `docs/adversarial_review/ADVERSARIAL_REVIEW.md`, section 9.
  - Linear fence parsing; refusal of a lone surrogate anywhere in the model text.
  - Runner:
    - keeps the strict-JSON refusal codes;
    - counts internal errors separately from refusals;
    - revokes an unspent admission;
    - holds the perimeter lock across intake and commit;
    - blocks nested promotion keys.
  - Perimeter:
    - binds each commit to the payload's declared letter and cost;
    - keeps an anchored head;
    - refuses replayed proposals;
    - never raises at intake.
  - Bridge:
    - binds each evaluation to its run;
    - requires a commit before promotion;
    - checks restated solver outputs;
    - makes its verifiers refuse instead of raising;
    - bounds the denial log;
    - widens custody to the solvers and the gluing check.
  - Solver tool: validation matches the bridge; off-cycle defect is reported, not hidden.
  - comp_assurance: overflow, NaN and IBAN-normalization fixes.
- Eight DEV tests strengthened so they fail when their fix is reverted. DEV-056 now sends a new proposal after its first commit, and the offline integration tests pass `api_key=""`.
- Added `code/tests/test_pr349_review_repairs.py` (24 tests). `verify.py`: `MIN_TESTS` 274 → 298; the new test file is required.
- Paper text unchanged. `PAPER_UPDATE_SUGGESTIONS.md`: corrected base commit, and custody, denial and promotion rows made accurate.
- AuthorityEffect: None.

## [v2.1.2] - 2026-09-23

- GAP-005..009 review repairs.
  - `code/governed_alpha/pipeline.py`: `promote()` documents that `LOCAL_GREEN_FOR_SCOPE` is
    tape-only when no handoffs are declared (composition samples are optional). New optional
    constructor parameter `required_handoffs` (default empty) and optional `handoff` name on
    `record_composition`: with declared handoffs, promotion needs one named sample per handoff.
    Declared handoffs enter the config digest and the receipt only when non-empty, so existing
    configurations keep their digests; replay carries named samples.
  - New `code/tests/test_promotion_scope.py` (6 tests; the handoff tests fail when the check is
    reverted). `verify.py`: `MIN_TESTS` 298 → 304; the new file is required.
  - `lean4/CompositionalAssurance/MasterSoundness.lean`: docstrings only. `Edge`/`Obs` carry only
    `Zero`; "image" and "kernel" are a predicate and a zero fiber, not subspaces;
    `master_soundness_criterion` is a definitional equivalence and does not establish detector
    adequacy (DetectorAdequacy OPEN).
  - Paper: EDITOR NOTEs at Stage 7 (authorization contract = `BridgeLicense`; promotion scope),
    at the §7.1 module list and at PO034-05. Ledger: new rows GOV-15 and GOV-16; GOV-CA-05 typing
    note. README tier table: GAP-009 `_02` now built.
- AuthorityEffect: None.

## [v2.1.3] - 2026-11-19

- Removed `jupyter_notebooks/`, `public_export/`, and the one-line `LICENSE` from this package.
  Appendix C already treated reviewer notebooks and decorative figure exports as non-evidence.
  The monograph title page states CC BY 4.0. `verify.py` no longer requires those paths.
- `code/generate_compositional_assurance_artifacts.py` requires `--export-dir` and does not
  recreate `public_export/`.
- README dependency path corrected from `../006_the_alpha_engine_replayable_harness` to
  `../000_the_alpha_engine_replayable_harness`, matching `code/governed_alpha/_alpha.py`.
- AuthorityEffect: None.

## [v2.2.0] - 2026-11-20

- Bound section 8 percentage and latency occurrences to pinned metrics, exact calculations, or the named offline fixture; corrected the network mean and narrowed unsupported performance and model claims. The original metrics files are unchanged.
- Identified the deterministic comparison as an offline fixture and separated it from the recorded live runs.

- Updated the paper text and report copies: narrowed the intake and axiom wording,
  labeled the recovery bound a conjecture with an unchecked sketch, scoped the
  AgentDojo description to the in-package simulator, corrected the turn 07 budget
  and G4 witness, and removed the unsupported flawless-auditability wording.
- The live axiom census and GOV machine-ledger changes are recorded in the sprint
  execution notes. Remaining Appendix A items remain open. AuthorityEffect: None.
