# ALEPHIR_REFACTOR_006 receipt: restore broken tests, portability, workspace membership, Clean Architecture

AuthorityEffect: None.

Scope: TARGET 006 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md`. Phase 01-05 authority, provenance, schema and accounting contracts are kept: no verifier, replay census, export receipt, schema contract, storage check, accounting refusal, sync or export-pool rule was weakened, and no data schema changed. `verified_mathematical_consolidation` stays refused (`archive-verification-unavailable`) until Phase 10. TARGET 007 was not started.

Labels: PROVED (formal proof), CHECKED (command run here, result shown), REPORTED (from the review, not re-run), ASSUMED (trusted, not checked), REFUTED (checked false), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `6e23a14bb7` (main after Phase 05 merge #1848) |
| Implementation commit | the head of this PR (`claude/alephir-refactor-06-consolidation`) |
| Rust | rustc/cargo 1.100.1; `cargo test --offline -j 1` (debug) |
| Lean | 4.35.0; `lake build AlephIR aleph-demand-check aleph-export-ir SeparationCapacity NormalFormsAlephIR` and `Aleph.0.0.0.0.{0..3}` in `fm/lean`: success |
| Python | 3.13.18; `python3 -m unittest discover -s tests -t .` in `omega_engine/alephir` |
| Machine | 4 vCPU, 15 GB RAM, Linux (cloud container) |

## Method

Baseline first, on the unmodified tree with Lean 4.35 on `PATH`: 767 run, failures 4, errors 5, skipped 7 (CHECKED). Each repair below was checked against that run; the Rust debug suite was also run on `6e23a14bb7` in a separate worktree to tell new failures from old ones.

## 1. Broken tests and fixtures

| Id | Defect | Before (CHECKED) | Repair | After (CHECKED) |
|---|---|---|---|---|
| 1a | `test_rust_engine_parity` imports `aleph_ir.infrastructure.expr_dag` under an old name | import error | `from aleph_ir.infrastructure import expr_dag as one` | passes |
| 1b | `test_store_compat_and_recovery` imports a removed `index` module | import error | imports `engine_client` only (the test never used `index`) | passes |
| 1c | Fixtures moved out of `atlas/ANA-000-ALEPH/docs/` while tests still point there | `dag_parity_sample.jsonl`, `laws.tsv` missing | `git mv` into `omega_engine/alephir/tests/fixtures/` (pilot files under `fixtures/pilot/`) | parity and detect tests pass |
| 1d | Fixtures deleted from the tree, tests still need them | `toolchain_mismatch.record.json`, pilot `results.tsv` missing | restored byte-exact from `9bbc88456a^` into `tests/fixtures/` | `test_toolchain_mismatch_flagged_not_promoted` passes; `test_detect` now FAILS (not skips) if the pilot dir is missing |
| 1e | `test_dv_r08` targets files that moved | failure | points to `fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean` and `fm/lean/lakefile.toml` | passes |
| 1f | `test_aleph_ir_006_custody.py` pins file hashes of the `research/aleph_ir_006` package. `c2fa448e1e` deleted that package (then under `omega_engine_one_aleph_ir/`) and replaced it with merged `docs/research_aleph_ir_006_merged*` files; `9bbc88456a` deleted those too | 4 failures | test file deleted: its subject was removed on purpose in two owner commits, and the merged files it could be re-pointed at are gone as well | n/a |
| 1g | Phase 05 live receipt test fails with `artifact_missing 11` when the `Aleph.0.0.0.0.*` oleans are not built | failure | builds documented; the test skips with the exact `lake build` command when fewer than 3 are present | passes with them built |
| 1h | `.gitattributes` had no line-ending rule for frozen fixtures | Windows checkout with `core.autocrlf` would change digests (REPORTED) | `text eol=lf` for `omega_engine/alephir/a4/*.json`, `a4/*.md`, `tests/fixtures/**`, `tests/*.lean` | `git ls-files --eol`: every fixture is `attr/text eol=lf`, 16 are `i/lf w/lf` and `toolchain_mismatch.record.json` is `i/none` (one line, no final newline, byte-exact with its source); `fm/lean/AlephIR` Lean fixtures are stored CRLF with `-text` and were left as they are |
| 1i | SQLite connections not closed: `with sqlite3.connect(...) as db` commits but never closes | Python 3.13: 15 `ResourceWarning: unclosed database`; a tracking `connect` wrapper named 5 sites | `with closing(sqlite3.connect(...)) as db, db:` in `declaration_audit.py`, `corpus_shards.py` and two tests; `Inventory` is now a context manager | tracker: 0 unclosed connections over the full suite |

## 2. Lean

| Id | Defect | Before (CHECKED) | Repair | After (CHECKED) |
|---|---|---|---|---|
| 2a | `AlephIR/Pilot/Checked.lean` imports `SeparationCapacity`, which the `SourceWalk` lib (srcDir `.`) claimed as a root while the file lives in `Math/InformationTheory/` | `unknown module prefix` | `SeparationCapacity` removed from `SourceWalk` roots, added (with `ObserverHierarchy`) to the `ReportFiberDescent` lib whose srcDir is `Math/InformationTheory` | `lake build SeparationCapacity` ok; `lake lean AlephIR/Pilot/Checked.lean` exit 0, all 12 `PilotPair`s "does not depend on any axioms" |
| 2b | The `NormalForms` lib had root module `AlephIR`, the same name as the `AlephIR` lib | `import AlephIR` was ambiguous between two libs | `fm/lean/NormalForms/AlephIR.lean` renamed `NormalFormsAlephIR.lean`, root `NormalFormsAlephIR`, comment in `lakefile.toml`; the Lean `namespace AlephIR` inside is unchanged (namespace split belongs to TARGET 010) | `lake build NormalFormsAlephIR` ok; `import AlephIR` resolves only to the AlephIR lib |

## 3. Windows portability

- New `aleph_ir/infrastructure/executables.py`: `exe_filename`, `tool_path`, `default_elan_bindir`, `cargo_binary` (release then debug), `lake_build_bin`. Every executable lookup (`export_ir_exe`, `engine_client.locate_engine_binary`, `verify_common.DEFAULT_LEAN`, `lean_demand_checker`, `wdp_reasoning`, `a4/run_a4.py`, three experiments, four tests) now goes through it, so `.exe` is added on Windows.
- New `aleph_ir/infrastructure/process_metrics.py`: `peak_rss_kb()` returns `None` when the POSIX `resource` module is absent. `a4/run_a4.py` reports peak memory as `null` there, uses `start_new_session` only on POSIX and `proc.kill()` on Windows.
- On a timeout the A4 wrapper kills the whole process tree on Windows (`taskkill /F /T`, then `proc.kill()`), since `lake` starts `lean` children; and `score()` treats an unmeasured peak (null) as "memory cap not checked" instead of raising `TypeError` (both found in the adversarial review, below).
- CHECKED on Linux only. A live Windows run is OPEN; the Windows branches above have not executed anywhere.

## 4. Clean Architecture

Python (`omega_engine/alephir`):

| Id | Defect | Repair | Check (CHECKED) |
|---|---|---|---|
| 4a | Context not registered in `governance-clean-arch` | `canonical_root: omega_engine/alephir`, `single_root_enforced: true` in `.agents/` and `.claude/skills/governance-clean-arch/bounded_contexts.yaml` | `check_single_root` and `check_pure_domain_sink` from the skill's scripts: 0 violations; fitness test reads both files |
| 4b | `use_cases/experiments.py` read files | `RepoFilesPort` protocol; `infrastructure/repo_files.RepoFiles` implements it; `entrypoints/ball.py` wires it | fitness scan |
| 4c | `domain/llr_oracle.py`, `domain/cochain_obstruction.py` had `main()` printing | pure `sweep_lines()` / `report_lines()`; new `entrypoints/domain_reference_checks.py` (`llr`, `cochain`) | output byte-identical to the old `main()` |
| 4d | `distinctions/quotient.py`, `quotient_checker.py` had CLI `main()` and `sys` | new `entrypoints/distinctions_solve.py`, `entrypoints/distinctions_check.py`, same arguments, output and exit codes; the checker entrypoint imports only the checker | fitness test checks checker independence |
| 4e | `domain/evaluate_methods.py` read the wall clock | `MethodResult.wall_s: float \| None = None`; `evaluate(..., clock=None)` times only when a clock is passed; `entrypoints/evaluate_cli.py` passes `time.perf_counter` | test asserts `None` without a clock |
| 4f | Bare `assert` as runtime checks in `detect_pairs.py`, `refine.py` (stripped under `-O`) | `domain/invariants.require` raising `InvariantViolation` | fitness scan: 0 asserts in pure layers |
| 4g | `domain/transport_canonical.__all__` named 26 undefined names; 17 files had unused imports | `__all__` trimmed; unused imports removed; `detect_records` and `use_cases/llr` use `PurePath` | fitness test: every `__all__` name defined |

The new `TestPureLayerIoFitness` (in `tests/test_clean_architecture_ddd_rop.py`) is an AST scan, not a proof: it catches the listed modules, builtins and `Path` methods, and can be evaded (for example by a function that receives an open file from outside). It scans `domain`, `use_cases` and `distinctions` for file/process/network I/O, `pathlib.Path`, clocks, `print`, `assert` and `__main__`, and includes a self-test that plants a violation and expects the scanner to find it.

Rust (`src/alephir`):

| Id | Defect | Repair | Check (CHECKED) |
|---|---|---|---|
| 4h | `domain/expr.rs` used `std::time::Instant` | `domain::expr::ElapsedClock` trait; `infrastructure/clock.rs` implements it for `Instant`; `corpus_ops`/`dag_ops` pass the clock in | r11 domain-purity scan |
| 4i | `index_conditions` policy lived in `infrastructure/store.rs` | `domain/conditions.rs` (`TRANSPORT_CERT_CAP = 12`, `ConditionRepository` trait, same policy); `store.rs` keeps the SQL in `SqlConditionRepository` | domain unit test with an in-memory repository; r6 storage tests unchanged and green |
| 4j | `analyze_families` policy lived in `store.rs` | `domain/families.rs` (`MAX_REPORT_LIMIT = 500`, `FamilyRepository` trait, same classification labels); `SqlFamilyRepository` holds the original SQL | r2 report tests unchanged and green |
| 4k | `IngestConfig` and `SCHEMA_VERSION` in `domain/ir_keys.rs` | moved to `application/corpus_ops.rs` and `infrastructure/store.rs` | r11: domain has no `rusqlite`/`std::fs`/`std::time`/`std::process`; application has no direct SQLite |

Workspace (4l): the repository has no root Cargo workspace; each engine crate under `src/` is its own workspace root (as `src/normal_forms`). `src/alephir/Cargo.toml` now starts with `[workspace]`, so a later parent workspace cannot capture it; r11 checks this.

## 5. Debug test stack (found here, not in the review)

`cargo test -j 1` (debug) aborted with `stack overflow` in `r7_phase04_accounting` on `6e23a14bb7` too (CHECKED in a worktree). The 1900-deep fixtures are built and dropped recursively by `serde_json`, which overflows the 2 MiB test thread in debug. The two tests that build them now run on a 64 MiB thread in debug (8 MiB in release) through `on_deep_fixture_stack`. No production code changed for this.

## Adversarial review of this PR (second pass, CHECKED)

Every receipt claim was checked against the diff; each code change was read for behaviour drift. Findings and repairs:

| Id | Finding | Repair | Check |
|---|---|---|---|
| R1 | `a4/run_a4.py score()` compared `None > int` on Windows, where the peak is null: `TypeError` on the first scored case | unmeasured peak skips only the memory cap; wall-time and exit-code caps still apply | code read; the Linux path is unchanged (A4 tests pass) |
| R2 | Windows timeout killed only `lake`, leaving `lean` children running | `taskkill /F /T /PID` then `proc.kill()` | not executable here (OPEN with the Windows run) |
| R3 | `index_conditions` in `store.rs` parsed every record into a `Value` before the policy ran: all type trees live at once (main held raw strings and parsed one row at a time) | rows are read as strings and parsed lazily inside the iterator the domain consumes | differential below still byte-identical |
| R4 | No test ran the moved CLIs (`distinctions_solve`, `distinctions_check`, `domain_reference_checks`) | new `tests/test_phase06_entrypoints.py`: solve then check, tampered receipt refused, usage exit 1, invalid input exit 2, both reference checks run, the pure modules no longer print | 4/4 |
| R5 | The Rust fitness scan missed grouped imports (`use std::{fs, ..}`), `super::infrastructure`, sub-directories, and treated any `#[cfg(test)]` item as the start of the test module (hiding the rest of the file) | grouped `std::{..}` expanded, `super::` paths added, recursive walk, only `#[cfg(test)] mod` ends the production part; self-test cases for each | r11 4/4 |
| R6 | The Python fitness scan did not forbid `importlib`, `__import__`, `urllib`, `http`, `ctypes`, `platform`, `asyncio` and similar | added, with self-test cases | 12/12 |
| R7 | The `conditions` unit test asserted `lgg == count(LGG)`, a tautology; no test anywhere reached the `SUPPORTED` transport branch or the cap of 12 | asserts exactly one LGG pair (1, 2) and a `SUPPORTED` certificate; new test: 15 matching theorems give 12 `SUPPORTED` then 3 `budget` | 2/2 |
| R8 | `repo_files.py` said tests pass an in-memory mapping; none does | wording corrected | n/a |
| R10 | The rename left `NF-16` pointing at the old path in `atlas/ANA-010-NORMAL-FORMS/` (`paper.md`, `paper_claim_ledger.md`, `paper_lean_reference_map.yaml`) and `fm/lean/NormalForms/README.md` | paths updated, change log v0.8.4 added; the YAML still parses | `lake build NormalForms`: 33 of 34 targets build, `NormalFormsAlephIR` replays with its axiom report unchanged; the one failure is `NormalFormsCore.lean:228/233` (`Decidable (Aleph.Obstruction.O ...)` not synthesized), a file this PR does not touch (OPEN, below) |
| R9 | Receipt claims on 1f (which commits deleted what) and 1h (`i/lf` for every fixture) were imprecise | corrected above | git log, `git ls-files --eol` |

Differential (old vs new Rust binary): `aleph-ir` built from `6e23a14bb7` and from this branch each ingested the same 1,220 declarations (seven `AlephIR.*` modules exported with `aleph-export-ir`, plus a renamed copy so normals and skeletons collide), then ran `generalize --mode index-conditions` and `analyze-families --min-cluster 2 --limit 500`. `worker_condition` (5,694 rows), `worker_normal` (244), `worker_pair` (187: 122 LGG; 65 transport, of which 12 `unsupported` within the cap of 12 and 53 `budget`; no `SUPPORTED` certificate occurred in this corpus; that branch and the cap are covered by the R7 unit tests), the index report and the 629 KB families report are byte-identical (CHECKED, after R3 too). Import check: every `from aleph_ir... import name` and every `module.attr` use of an `aleph_ir` module alias in `omega_engine/alephir` resolves after the unused-import removal (script, 0 unresolved). No `python -m` invocation of the moved CLIs exists elsewhere in the repo (`git grep`).

Counterclaims kept open: the fitness scans are heuristic (above); the Windows branches are unexecuted; the deleted custody test removes a check rather than repairing it (justified by 1f, not proved harmless); `cargo test` passing in debug does not show the release build is unchanged beyond the shared code (release was built and used by the Python suite).

## API moves (no data schema changed)

- Python CLIs moved to `aleph_ir/entrypoints/`: `domain_reference_checks.py`, `distinctions_solve.py`, `distinctions_check.py`; `python -m aleph_ir.domain.llr_oracle` and friends no longer run a CLI.
- `evaluate_scoring.evaluate` takes `clock=`; `MethodResult.wall_s` is `None` without one.
- `use_cases.experiments.fixture_report / experiment_a / experiment_reports` take a `RepoFilesPort`.
- Rust: `aleph_ir::application::corpus_ops::IngestConfig`, `aleph_ir::infrastructure::store::SCHEMA_VERSION`; `intern_with_budget` takes `Option<&C: ElapsedClock>`.
- Lean: module `NormalFormsAlephIR` (was `AlephIR` in the `NormalForms` lib).

## Test results (CHECKED)

| Command | Result |
|---|---|
| `cargo test --offline -j 1` (src/alephir, debug), after the adversarial review | 151 passed, 0 failed (lib 74 incl. the new cap test; first pass 150: lib 73, distinctions_parity 2, m1 3, r10 25, r11 4, r2 5, r4 4, r6 11, r7 11, r8 2, r9 10) |
| same on `6e23a14bb7` | aborted in r7 (stack overflow), see 5 |
| `python3 -m unittest discover -s tests -t .` (Lean 4.35 on `PATH`, exporter, demand checker and `Aleph.0.0.0.0.*` built) | after the adversarial review: 776 run (181 s; +4 entrypoint tests), OK: 0 failures, 0 errors, skipped 5, expected failures 1; with `-W always::ResourceWarning`: 0 warnings (first pass: 772 run, same result) |
| baseline on `6e23a14bb7` | 767 run, failures 4, errors 5, skipped 7 |
| unclosed-connection tracker over the full suite | before: 15 unclosed (5 sites); after: 0 |

Remaining skips (each names its reason; none is a shipped fixture): `declaration_audit` live test (needs `ALEPH_AUDIT_TEST_LEAN_PATH` and an external Lean project), Mathlib `Group/Defs.olean` (external), strict-present pilot byte comparison (needs an external baseline run), opt-in kill/restart test, Lean 4.33 release test. One expected failure: `test_relocated_root_and_receipts` (its evidence receipts were never committed).

## Unsupported or deferred (OPEN)

- Retire the Python duplicates of Rust-owned algorithms: not done. `worker.py` still runs the Lean INDEX/REPLAY stages and `Inventory.scan` carries classification and reuse fields that `aleph-ir sync` does not produce, so removing them needs a client rewrite first. Callers today (production / tests): `ir` 14/13, `generalize` 8/4, `detect_pairs` 6/4, `detect_laws` 3/2, `detect_records` 8/7, `detect_alias_subterms` 3/2, `obstruction` 4/4, `refine` 4/5, `component_boundary` 2/4, `module_identity` 14/5. `test_phase05_rust_corpus.py` stays the parity guard.
- Windows live run: not possible in this container.
- `AlephIR/Pilot/Bridge.lean` has a separate proof error at 63:6 (`rw [← adequate_iff_quotient]` pattern mismatch); `Probe.transportCriterion` depends on `sorryAx`. Not in this target; not fixed.
- The `governance-clean-arch` scripts' default manifest path points to a non-existent `omega_engine/moscow/operads/skills/...`; the check functions were called with the real path. Not fixed here.
- `declaration_audit` live test stays opt-in (external Lean project).
- `lake build NormalForms` fails at `NormalForms/NormalFormsCore.lean:228` and `:233` (`failed to synthesize Decidable (Aleph.Obstruction.O ...)`). Not caused here: neither the file nor its import is touched by this PR, and the file was last changed on main in `e00b4fc5ce`. Not fixed.

## Phase 07 handoff

- Python and Rust suites are green with no silent skip on shipped fixtures, provided Lean 4.35 is on `PATH` and the Lake executables are built (without Lean on `PATH` about 116 Lean-dependent tests skip, each naming the reason); the Clean Architecture fitness tests (`TestPureLayerIoFitness`, r11) now fail on new I/O in pure layers.
- Retiring the Python duplicates is the largest open item; start from the caller inventory above.
- No claim of Lean reconstruction, mathematical equivalence, verified consolidation or corpus-wide compression is made.
