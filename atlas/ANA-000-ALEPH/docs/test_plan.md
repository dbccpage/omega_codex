# Aleph IR Persistent Test Plan

AuthorityEffect: None. Baseline commit: `b6cd3b49c135dfc4da343b6476aa842c502682f7`.
Status labels: `PROVED` / `CHECKED` / `ASSUMED` / `CONJECTURE` / `NOT_RUN` / `REFUTED`.

Note: On Windows, run Python tests with `cwd=omega_engine/alephir` in small sequential batches (1–3 files; no whole-suite sweeps).

## Test Matrix (T01–T15)

| ID | Family | Existing Owners / Tests | Rust Tests | Lean Specification | Adversarial / Degenerate Cases | Current Status |
| --- | --- | --- | --- | --- | --- | --- |
| T01 | Inventory completeness | `tests/test_inventory_ir_index.py`, `tests/test_ir003_inventory.py`, `tests/test_component_boundary.py` | `src/alephir/src/lib.rs` (3 tests) | `ComponentBoundary.lean` | Empty path, quoted dotted `A.«B.C»`, duplicate `canon_module`, missing/deleted files, interrupted walk | `CHECKED` (Python 70/70 batch 2 + 15/15 batch 1; Rust 3/3) |
| T02 | Extraction & receipt validation | `lean/ExportIR.lean`, `aleph_ir/export_receipt.py`, `tests/test_corpus.py`, `tests/test_production_defects.py`, `tests/run_regression.py` | `expr::tests::empty_corpus_and_duplicate_identity_refuse` | `ExportIR.lean` | Truncated stream, wrong toolchain, missing receipt, duplicate `(module, name)`, FNV-1a-64 vs SHA-256 mismatch | `CHECKED` (partial: 58-decl `Obstruction` exported OK under `4.33.0`; `run_regression.py` 3 CRLF FAIL + 5 SKIP) |
| T03 | Serialization & reconstruction | `aleph_ir/ir.py`, `production.py`, `one.py`, `one_codec.py`, `tests/test_ball_production.py`, `tests/test_remediation_slice_a.py` | `expr::tests::shared_subterms_hash_cons_and_reconstruct_arbitrarily_large_nat` | `AlephCore/AlephIR.lean` (`AbsorbedExpr`) | Corrupted archive, cycle/forward edge, `nat > u64::MAX`, escaped Unicode strings, `bool` vs `int`, bad arity | `CHECKED` (58-decl `Obstruction` 0 failures across `ir.Interner`, `ball`, `one_codec`, Rust `expr.rs`) |
| T04 | Python/Rust differential parity | `tests/test_rust_engine_parity.py`, `tests/fixtures/dag_parity_sample.jsonl` | `src/alephir` (`aleph-ir` CLI) | `ComponentBoundary.lean`, `AlephCore/AlephIR.lean` | Unicode quoted names, nested binders, `let`, `proj`, `sort max`, `One.AbsorbedExpr` level/bi collisions, `EngineError` vs `Refused` | `CHECKED` (4/4 fixture + 3,434/3,434 SHA-256 `expr-node-v2` keys on 58-decl `Obstruction`) |
| T05 | Normal-form idempotence | `tests/test_llr_combined.py`, `tests/test_llr_integration.py`, `tests/test_aleph_ir_005.py` | `NOT_RUN` | `AlephCore/Future.lean` (`mergeable_idempotent`) | Singleton/empty carriers, repeated normalization, NF02–NF06 | `CHECKED` (LLR/Python finite only); Rust NF02–NF06 `NOT_RUN` |
| T06 | Demand preservation | `tests/test_transport_ir.py`, `tests/test_distinction_contract.py`, `tests/test_ir003_contract.py` | `NOT_RUN` | `AlephCore/Core.lean` (`Factors`, `FiberConstant`, `realized_fiber_decode_iff`) | Empty source (`empty_source_no_O_and_no_factors`), vacuous `False`/`Empty` binders, specialized `P 0 ↔ Q 0`, conditional edges | `CHECKED` (Python finite/Lean fixtures; `test_ir003_contract` included in batch) |
| T07 | Obstruction counterexamples | `tests/test_verify_obstruction_refine.py`, `tests/test_finite_lift_obstruction.py`, `tests/test_step1_defects.py` | `expr::tests::absorbed_expr_forgets_universe_levels_and_reports_obstruction` | `AlephCore/Core.lean` (`O_blocks_factors`), `FiniteLiftObstruction.lean` | Equal hash/report with unequal observation, 3-way lawful-response failure, non-coboundary triangle `(1,1,1)` | `CHECKED` (`test_verify_obstruction_refine` 50/51, 1 hardcoded `4.35.0` FAIL; `One.AbsorbedExpr` witness verified) |
| T08 | Lift adequacy | `tests/test_lift_forget.py`, `tests/test_finite_lift_obstruction.py` | `NOT_RUN` | `AlephCore/Core.lean` (`joint_adequate`, `joint_least`), `AlephCore/Aleph.lean` (`Aleph.Capacity`) | Outside-carrier demand, uncompelled lift, empty expr to Unit | `CHECKED` (Python finite only); Rust `NOT_RUN` |
| T09 | Forget & residual accounting | `tests/test_lift_forget.py`, `tests/test_transport_ir.py`, `aleph_ir/compression.py` | `expr.rs` (`residual_only_nodes`) | `AlephCore/Dual.Words`, `AlephCore/AlephIR.lean` (`IR2Packet.forgetToIR1`) | Residual-only `let`/`proj`/`nat`/`str`/symbolic `sort`, IR1 vs IR2 cycle separation, denominator includes dictionary/residuals | `CHECKED` (514 residual-only nodes matched Python/Rust on 58-decl `Obstruction`); full cost model `NOT_RUN` |
| T10 | Future equivalence & separating continuations | `distinctions/cp2/test_cp2.py`, `distinctions/cp3/test_marked.py`, `tests/test_verify_obstruction_refine.py` | `NOT_RUN` | `AlephCore/Future.lean` (`countdown_sharp`, `refusal_only_separation`, `cost_only_separation`), `AlephCore/AlephIR.lean` (`IR3Automaton`) | Presently identical states with different futures, refusal-only, exact rational cost-only (`1/3` vs `2/3`), disabled costs inert, empty alphabet `Fin 0` | `NOT_RUN` (for Rust & fresh Lean replay in this session); cp2/cp3 historical scripts not re-run |
| T11 | Lean replay & axiom audits | `tests/test_evaluate_adversarial.py`, `tests/test_verify_obstruction_refine.py`, `tests/test_remediation_slice_b.py`, `tests/test_schemas_e2e.py` | `NOT_RUN` | `AlephCore/Core.lean`, `AlephCore/Future.lean`, `AlephCore/DifferentialAudit/RegressionControls.lean` | `sorryAx` demotion, `native_decide` ban, `4.33.0` vs `4.34.1` vs `4.35.0` mismatch, `Init` unresolved on Windows | `REFUTED` / failing baseline checks (3 hardcoded `4.35.0` assertions + 1 Windows `Init` manifest check; no fresh `lake build` run) |
| T12 | Retrieval accuracy | `aleph_ir/evaluate.py`, `tests/test_detect.py`, `tests/run_regression.py` | `NOT_RUN` | — | Hot bucket cutoff, `same_name_different_meaning`, `altered_literal`, `wrapper_obscured`, ambiguous query names | `CHECKED` (`test_detect` 34/34; pilot eval blocked on missing `decl.jsonl`) |
| T13 | Performance & resource consumption | `benchmarks.jsonl` | `aleph-ir dag-stats --max-nodes` (`expr::tests::budget_exhaustion_is_outcome_not_engine_error`) | — | Memory/node budget exhaustion (`BudgetExhausted` exit 13), raw vs zlib bytes (`one_codec` 2.31x zlib regression found) | `CHECKED` (C00 58-decl measured: Rust 20.2 ms internal / 30.9 ms subprocess vs Python 455.9 ms combined) |
| T14 | Interrupted execution & recovery | `tests/test_production_defects.py`, `tests/test_ir003_inventory.py`, `tests/test_ball_production.py` | `NOT_RUN` | — | Torn checkpoint, stale verification receipt, dependency-digest invalidation, sibling batch isolation | `CHECKED` (Python unit tests only; Rust recovery `NOT_RUN`) |
| T15 | LLM token & cost measurements | `research/aleph_ir_006/` (historical docs/receipts only) | `NOT_RUN` | — | Provider credential hygiene, zero secret logging | `NOT_RUN` |

## Specification -> Rust -> Executable Test Mapping

| Mathematical Spec (Lean) | Rust Implementation (`src/alephir`) | Reference Python | Executable Tests |
| --- | --- | --- | --- |
| `ComponentBoundary.lean` (`flatten`, `parent`, `stableBit_iff_eq`) | `src/lib.rs` (`Component`, `ModulePath`, `display`, `parent`, `stable`, `stable_class_count`, `witness_paths`) | `aleph_ir/component_boundary.py` | `cargo test` (3), `test_component_boundary.py`, `test_rust_engine_parity.py` |
| `AlephCore/AlephIR.lean` (`AbsorbedExpr`, `IR1Packet` fiber collisions) | `src/expr.rs` (`observe_view`, `ExprInterner::first_obstruction`) | `aleph_ir/one.py` (`observe`, `Archive.address`) | `expr::tests::absorbed_expr_*`, `test_one.py`, `test_rust_engine_parity.py` |
| `expr-node-v2` DAG contract (`ir.py` / `index.py`) | `src/expr.rs` (`node_content_key`, `ExprInterner::intern`, `reconstruct`) | `aleph_ir/ir.py` (`Interner`) | `expr::tests::shared_subterms_*`, `test_rust_engine_parity.py`, 58-decl differential run |
| Outcome separation (M01) | `src/outcome.rs` (`MathematicalOutcome<T>`, `EngineError`, `EngineEnvelope<T>`) | `aleph_ir/engine_client.py` (`EngineResponse`, `EngineClientError`) | `outcome::tests::*`, `expr::tests::budget_*`, `expr::tests::malformed_*`, `test_rust_engine_parity.py` |
| `AlephCore/Core.lean` (`O`, `Factors`, `Joint`, `RealizedFiber`) | `NOT_RUN` (planned M06) | `aleph_ir/obstruction.py`, `aleph_ir/lift_forget.py`, `aleph_ir/transport_ir.py` | `test_verify_obstruction_refine.py`, `test_lift_forget.py`, `test_transport_ir.py` |
| `AlephCore/Future.lean` (`FutureTable`, `Mergeable`, `extractSep`, `countdown_sharp`) | `NOT_RUN` (planned M07) | `distinctions/cp2/{quotient,checker}.py` | `AlephCore/DifferentialAudit/RegressionControls.lean` (`NOT_RUN` fresh replay here) |
| `AlephCore/AlephIR.lean` (`IR2Packet`, `IR4Closure`) | `NOT_RUN` (planned M02/M07) | `aleph_ir/one.py` (`dependencies`), `aleph_ir/inventory.py` | `test_one.py`, `test_ir003_inventory.py` |

## Baseline Test Suite Results (2026-12-18, `b6cd3b49c1`, Lean `4.33.0`, Python `3.14.2`, Rust `1.99.0`)

| Command / Batch | Result | Notes |
| --- | --- | --- |
| `cargo test --offline --manifest-path src/alephir/Cargo.toml` (baseline) | 3 passed, 0 failed | Before bounded slice |
| `cargo test --offline --manifest-path src/alephir/Cargo.toml` (post-slice) | 10 passed, 0 failed | Debug + release built offline |
| `python omega_engine/alephir/tests/run_regression.py` | 13 PASS, 3 FAIL, 5 SKIP | CRLF checkout on `pilot/evidence/*.tsv`; LF hashes match manifest 100%; `~/workspace/aleph_ir/work/baseline/run` absent |
| Batch 1: `test_component_boundary`, `test_one`, `test_corpus` | 15 OK (0.065s) | |
| Batch 2: `test_inventory_ir_index`, `test_ir003_index`, `test_ir003_inventory` | 70 OK (2.681s) | 1 `ResourceWarning` unclosed sqlite3 in `inventory.py:649` |
| `test_detect` | 34 OK (0.023s) | |
| `test_generalize_nested_binders` | 25 OK (0.012s) | |
| Batch 3b: `test_verify_obstruction_refine`, `test_lift_forget`, `test_distinction_contract` | 50 passed, 1 FAILED (81.044s) | `test_equal_defs_exact_structural` expects `"4.35.0"`, got `4.33.0 ... [toolchain-upgraded]` |
| Batch 5: `test_production_defects`, `test_ball_production`, `test_aleph_ir_005` | 62 OK (1.891s) | |
| Batch 6: `test_remediation_slice_a`, `test_remediation_slice_b`, `test_slice_c_audit` | 46 passed, 1 FAILED (42.281s) | `test_manifest_labelling_and_recorded_environment`: `unresolved_modules=['Init']` on Windows |
| Batch 7: `test_transport_ir`, `test_step1_defects`, `test_finite_lift_obstruction` | 104 OK (0.498s) | |
| Batch 8: `test_llr_combined`, `test_llr_integration`, `test_aleph_ir_006_custody` | 14 OK (0.106s) | |
| `test_evaluate_adversarial` | 14 passed, 1 FAILED (8.130s) | `test_toolchain_mismatch_fixture` expects `"4.35.0"`, got `"4.33.0"` |
| Batch 9: `test_ir003_contract`, `test_schemas_e2e` | 32 passed, 1 FAILED, 1 skipped (16.546s) | `test_end_to_end` expects `"4.35.0"`, got `"4.33.0"` |
| `test_rust_engine_parity` (new) | 4 OK (0.077s) | Cross-language parity + outcomes + errors |
| `code/rust/checks/normal_forms` | `NOT_RUN` | Outside M00 edit scope; `dag/derivations/10_snf_retirement/contracts_json` verified present *(historical path, retired/not in current tree)* |
| `One` Lake build / replay | `NOT_RUN` | Precompiled `One.olean`, `AlephCore/{Core,Aleph,AlephIR}.olean` present; `Future`/`DifferentialAudit` not rebuilt |

## Iteration 003 Verification Results (2026-12-18, base `b6045bea8b`, Lean `4.33.0`, Python `3.12.10`, Rust `1.99.0`)

| Check | Command | Result | Status |
| --- | --- | --- | --- |
| Rust `aleph-ir` unit tests (with bundled SQLite + R07/R08 tests) | `CARGO_HOME=$HOME/.cargo cargo test --offline --manifest-path src/alephir/Cargo.toml` | `15 passed, 0 failed` (0 warnings, 0.04s) | `CHECKED` |
| Rust release build (`aleph-ir.exe` w/ bundled SQLite) | `CARGO_HOME=$HOME/.cargo cargo build --offline --release --manifest-path src/alephir/Cargo.toml` | exit `0` (18.81s) | `CHECKED` |
| Pilot regression pack (LF `.gitattributes`) | `py -3.12 omega_engine/alephir/tests/run_regression.py` | `pass=16 fail=0 skip=5` (exit `0`) | `CHECKED` |
| Windows `Init` resolution (`lean --print-libdir` fix) | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_remediation_slice_b.TestEnvPartialFingerprint -v` | `5 passed, 0 failed` (7.089s) | `CHECKED` |
| Rust `normal_forms` checker (R10 diagnosis) | `cargo test --offline --manifest-path code/rust/Cargo.toml -p normal_forms` | `7 passed, 1 failed` (`naming_rule.json` stale manifest from `1e7e55c620` + CRLF) | `REFUTED` / known stale manifest *(historical path, retired/not in current tree)* |
| C00 witness replay + tamper rejection | `aleph-ir verify-witness --input c00.jsonl --witness c00_witness.json` | Valid exit `0` (`structural-fiber-collision-only`); bad contract exit `11` | `CHECKED` (independent replay) |
| C00 differential parity + restart idempotence | `store.rs` vs `ir.py` / `index.py` (58 decls, 2,072 nodes) | `EXACT_MATCH` (interrupted at 20 + resumed == uninterrupted) | `CHECKED` |
| C01 differential parity + restart idempotence | `store.rs` vs `ir.py` / `index.py` (10 modules, 660 decls, 16,189 nodes) | `EXACT_MATCH` (interrupted at 200 + resumed == uninterrupted) | `CHECKED` |
| C00/C01 exact retrieval & inspect | `aleph-ir query` + `aleph-ir inspect` | `verified_round_trip: true` | `CHECKED` |
| `AlephCore/` Lean fresh `lake build` & axiom audit | Source grep only (`0` `sorry`/`admit`/`axiom` decls; `One.olean` dated `2026-12-16`) | `NOT_RUN` (no fresh rebuild executed) | `NOT_RUN` |
| C02 (100-module corpus) & peak RSS | — | `NOT_RUN` | `NOT_RUN` |

## Iteration 004 Verification Results (2026-12-18, base `b6045bea8b`, Lean `4.33.0`, Python `3.12.10`, Rust `1.99.0`)

| Check | Command | Result | Status |
| --- | --- | --- | --- |
| Rust `aleph-ir` unit tests (R12 + `parse_json_bounded`) | `CARGO_HOME=$HOME/.cargo cargo test --offline --manifest-path src/alephir/Cargo.toml` | `15 passed, 0 failed` (0 warnings) | `CHECKED` |
| R13/R15 compat & crash recovery | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_store_compat_and_recovery -v` | `4 passed, 0 failed` (0 warnings) | `CHECKED` |
| R14 `normal_forms` checker | `cargo test --offline --manifest-path code/rust/Cargo.toml -p normal_forms` | exit `0` (`contracts_catalog` `8/8`) | `CHECKED` *(historical path, retired/not in current tree)* |
| Fresh `AlephCore/` Lean build & axiom audit | `lake build AlephCore` (`ANA-000-ALEPH/lean4`, historical path, retired 2026-12-27; canonical target: `lake --dir fm/lean build AlephCore aleph-lean-check AlephIR`) | `16/16` built, exit `0`, `380` `#print axioms`, `0` `sorryAx`/`ofReduceBool`/`trustCompiler` | `PROVED` (on host `4.33.0`, historical; live `v4.35.0` target in `fm/lean`) |
| `test_evaluate_adversarial` | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_evaluate_adversarial -v` | `15 passed, 0 failed` | `CHECKED` |
| `test_schemas_e2e` | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_schemas_e2e -v` | `12 passed, 0 failed, 1 skipped` | `CHECKED` |
| `test_verify_obstruction_refine` | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_verify_obstruction_refine -v` | `36 passed, 0 failed` | `CHECKED` |
| Pilot regression pack | `py -3.12 omega_engine/alephir/tests/run_regression.py` | `pass=16 fail=0 skip=5` (exit `0`) | `CHECKED` |
| C02 export + ingest + parity + Peak RSS | `ExportIR.lean --pairs` (100 req / 99 emitted, 7,185 decls, 183,519 nodes) | `EXACT_MATCH` counts, `216.83 MB` Peak RSS, `integrity_check=ok` | `CHECKED` |
| RET00–RET04 & mechanism exp (C02) | `py -3.12 -m aleph_ir.retrieval_eval --db c02_bench.sqlite --mechanism-exp` | exit `0` (provisional metrics; 28 cross-theorem pairs) | `CHECKED` (provisional) |
| C03 (~687 Aleph modules) | — | Deferred to Iteration 005 | `NOT_RUN` |

## Aleph IR V0 Verification Results (2026-12-19, base `9d7f1dc59d`, Lean `4.33.0`, Rust `1.99.0`, Python `3.12.10`)

| Check | Command | Result | Status |
| --- | --- | --- | --- |
| `FiniteLiftObstruction` consolidated into Aleph | `lean fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean` | exit `0` (`[propext, Quot.sound]`, `0` `sorry`) | `PROVED` |
| Native Lean `aleph-demand-check.exe` build | `lake build aleph-demand-check` (`omega_engine/alephir/lean`) | `4/4` jobs, exit `0`, `[propext]` max | `PROVED` / `CHECKED` |
| V0 integrated suite (native Lean diff, LLR, Omega, 8 adversarial, PG bridge) | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_aleph_ir_v0 -v` | `6 passed, 0 failed` (`1.035s`) | `CHECKED` |
| Optimized `detect.py` + `005` suite | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_detect tests.test_aleph_ir_005 -v` | `79 passed, 0 failed` (`0.501s`) | `CHECKED` |
| `finite_lift`, `rust_engine_parity`, `store_compat_and_recovery` | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_finite_lift_obstruction tests.test_rust_engine_parity tests.test_store_compat_and_recovery -v` | `9 passed, 0 failed` (`0.841s`) | `CHECKED` |
| Rust `aleph-ir` unit tests | `CARGO_HOME=$HOME/.cargo cargo test --offline --manifest-path src/alephir/Cargo.toml` | `15 passed, 0 failed` (`0.04s`) | `CHECKED` |
| Pilot regression pack | `py -3.12 omega_engine/alephir/tests/run_regression.py` | `pass=16 fail=0 skip=5` (exit `0`) | `CHECKED` |
| Full `fm/lean/Aleph` inventory + 20-file incremental test | `Inventory.scan` (`batch=300`) | `1,152` discovered (`1,106` `.lean`, `802` `.olean`, `613` complete), `10` stale / `10` untouched | `CHECKED` |
| C03 full Aleph export + Rust SQLite ingest | `ExportIR.lean --pairs` (`9` batches) + `aleph-ir.exe ingest --batch-size 100` | `55,060` decls, `1,093,269` nodes, `129.25 s`, `1,262.66 MB` Peak RSS, `quick_check=ok`, `0` FK errors | `CHECKED` |

## O2 / O1 / O4 Verification Results (2026-12-19, base `5d71f11968`, Lean `4.33.0` / `Math` `4.34.1`, Rust `1.99.0`, Python `3.12.10`)

| Check | Command | Result | Status |
| --- | --- | --- | --- |
| O2 Rust `aleph-ir` unit tests (bounded cache + `last_insert_rowid`) | `CARGO_HOME=$HOME/.cargo cargo test --offline --manifest-path src/alephir/Cargo.toml` | `15 passed, 0 failed` (`0.03s`); release build OK (`3.16s`) | `CHECKED` |
| O2 Parity, cross-language compat & real `proc.kill()` recovery | `PYTHONPATH=omega_engine/alephir py -3.12 -m unittest tests.test_rust_engine_parity tests.test_store_compat_and_recovery -v` | `8 passed, 0 failed` (`0.831s`) | `CHECKED` |
| O2 C03 bounded-cache ingest (`55,060` decls, `1,093,269` unique nodes) | `aleph-ir.exe ingest --batch-size 100` (`task-838`) | **`77.36 MB` Peak RSS** (`16.32×` reduction from `1,262.66 MB`), **`115.31 s`** (`477.5 decls/s`), `parity_vs_prev_c03=true`, `quick_check=ok`, `0` FK violations | `CHECKED` |
| O1 Deduplicated `RET00`–`RET05` eval on C02 (`9` scored queries, `Q08` excluded) | `PYTHONPATH=omega_engine/alephir py -3.12 -m aleph_ir.retrieval_eval --db c02_bench.sqlite --queries tests/fixtures/retrieval_query_set_v1.jsonl` | `RET05_hybrid`: `P@10=0.1667`, `R@10=0.5556`, `Hits@10=0.7778`, `MRR=0.5926`; `RET04_mechanism`: `Hits@10=0.8889`, `misleading@10=0.0` | `CHECKED` (pending human sign-off) |
| O4 Read-only `fm/lean/Math/Algebra` (`4.34.1`) inventory shard | `Inventory.scan` (`batch=500`, `6` passes) | `2,135` `.lean` files (`ok=2135`), `4,823.4 ms` (`442.6 files/s`), `3,977,216 B` DB, `4,383` resolved / `1,213` external edges, `0` ambiguous/dup, `8` complete closures | `CHECKED` |

## Dual-Vertical Convergence Verification Results (2026-12-19, base `507f8c641d`, Lean `4.33.0` / `Math` `4.34.1` / `MUB` `4.36.0`, Rust `1.99.0`, Python `3.12.10`)

| Check | Command | Result | Status |
| --- | --- | --- | --- |
| Rust `aleph-ir` unit tests (`expr.rs` structural sigs + `store.rs` `decl_dep`/`decl_structural_sig` + CLI) | `CARGO_HOME=$env:USERPROFILE\.cargo cargo test --offline --manifest-path src/alephir/Cargo.toml` | `19 passed, 0 failed` (`0.06s`); release build OK (`7.30s`) | `CHECKED` |
| Python/Rust parity, schema compat & crash recovery | `tests.test_rust_engine_parity` + `tests.test_store_compat_and_recovery` | `8 passed, 0 failed` | `CHECKED` |
| Dual-vertical unit & integration suite | `tests.test_dual_vertical_v1` | `3 passed, 0 failed` (`4.227s`) | `CHECKED` |
| `fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean` | `lake env lean` (`fm/lean`, Lean `4.33.0`) | exit `0`, `.olean` written, `9/11` zero-axiom, `2/11` `[propext]` (`0` `sorry`) | `PROVED` |
| `fm/lean/Aleph/0.0.0.0.0.PreMark.lean` | `lake env lean` (`fm/lean`, Lean `4.33.0`) | exit `0`, `.olean` written, `4/4` zero-axiom (`0` `sorry`) | `PROVED` |
| `fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean` | `lake env lean "Aleph/0.0.0.0.8.GenerativeReconstruction.lean"` (`fm/lean`, Lean `4.33.0`) | exit `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `Classical.choice`, `36/45` zero-axiom, `9/45` `[propext]`/`[Quot.sound]` | `PROVED` (bounded models) |
| `C01-proofs` (`v4.33.0`, `--include-proofs --max-body-nodes 50000`) | `aleph_ir/corpus_pipeline.py` | `23/23` modules, `2,152` decls (`737` thm bodies, `1,845/1,845` def+thm), `24,397` deps, `25.28 MB` Peak RSS, `qc=ok`, `0` FK errors, `5/5` `inspect` round-trips | `CHECKED` |
| `M01-Mathlib` (`v4.36.0`, `.olean.private` merge, proof bodies omitted) | `aleph_ir/corpus_pipeline.py` | `154/275` receipts (`3` batches `0xC0000005`, `2` truncated lines dropped), `16,962` decls (`12,750` `theorem`, `0` misclassified `axiom`s), `206,702` deps, `54.85 MB` Peak RSS, `qc=ok`, `0` FK errors | `CHECKED` (partial batch recovery) |
| `C03-clean` (`v4.33.0`, `158` orphan `.olean`s excluded, proof bodies omitted) | `aleph_ir/corpus_pipeline.py` | `698/698` live `.olean`s, `63,619` decls, `597,437` deps, `1,291,215` unique / `7,547,614` visits, `77.91 MB` Peak RSS, `qc=ok`, `0` FK errors, `0` dropped lines | `CHECKED` |
| `I04-Math-10k` (`v4.34.1`, read-only source inventory) | `aleph_ir/corpus_pipeline.py` | `11,582` `.lean` files across `8` roots (`ok:11582`), `25,188` resolved / `8,397` unresolved, `0` ambiguous/dup, `121` complete closures, `49,841.89 ms` (`232.4 files/s`) | `CHECKED` (`source_inventory_only`) |

## PR #1559 Review Repair Verification Results (2026-12-19)

| Check | Command | Result | Status |
| --- | --- | --- | --- |
| Rust `aleph-ir` unit tests (incl. A04 backfill, A05 dep status, A06 capture/collision/under-app/mdata) | `CARGO_HOME=$env:USERPROFILE\.cargo cargo test --offline --manifest-path src/alephir/Cargo.toml` | `24 passed, 0 failed` (`0.06s`); release build OK (`4.79s`) | `CHECKED` |
| Python dual-vertical + parity + compat/crash recovery | `tests.test_dual_vertical_v1`, `tests.test_rust_engine_parity`, `tests.test_store_compat_and_recovery` | `11 passed, 0 failed` (`5.182s`) | `CHECKED` |
| A02 regression (`Multiset.olean`, `v4.36.0`) | `elan run leanprover/lean4:v4.36.0 lean --run ExportIR.lean .../Multiset.olean` | `EXIT=0`, `records_emitted=17`, `records_omitted=14`, `module_private_checked=true` | `CHECKED` |
| `ExportIR.lean` `v4.33.0` compatibility smoke test | `elan run leanprover/lean4:v4.33.0 lean --run ExportIR.lean .../0.0.0.0.3.Obstruction.olean` | `EXIT=0`, `records_emitted=58`, `records_omitted=5` | `CHECKED` |
| DV-01 `M01-Mathlib-fixed` (`v4.36.0`, `readModuleDataParts`) | `scratch/run_dv01_m01.py` | `272/272` modules, `export_complete=true`, `0` failed batches, `0` dropped lines, `16,199` decls (`0` misclassified `axiom`s), `77.38 MB` Rust RSS, `qc=ok`, `0` FK errors | `CHECKED` |
| DV-03 `Mathlib.Algebra.Group.*` mechanical anti-unification | `scratch/dv03_group_family.py` | `N=4,026`, `K=340`, `R=742` (`0` round-trip failures), `C_R=0.1843`, `C_F=2.1824`, `1.911×` net byte ratio (`template+params`), `E_eliminated_lean_verified=0` | `CHECKED` (structural only) |

## DV-03 Lean Replay & `PairQuotient` Migration Checks (2026-12-19)

| Check | Command | Result | Status |
| --- | --- | --- | --- |
| DV-03 Lean `v4.36.0` replay (`5` clusters, `N=30`, `K=5`) | `lake env lean scratch/dv03_replay.lean` (`fm/lean/Math/MUB`, read-only) | `DV03_EXIT=0`, `R=30/30`, `E_eliminated_lean_verified=25`, `16/16` audited symbols zero-axiom (5 `def`→`theorem` linter warnings) | `PROVED` (sampled one-law templates) |
| `fm/lean/Aleph/0.1.1.0.1.PairQuotient.lean` (`R14`/`R16` migration) | `lake env lean "Aleph/0.1.1.0.1.PairQuotient.lean" -o ...` (`fm/lean`, Lean `4.33.0`) | `PQ_EXIT=0`, `0` errors, `0` warnings, `0` `sorry`, `0` `Classical.choice`, `[propext, Quot.sound]` max | `PROVED` |
| DV-03 multi-law derived Lean `v4.36.0` replay (`5` clusters, `N=10`, `K=5`) | `lake env lean scratch/dv03_multilaw_replay.lean` (`fm/lean/Math/MUB`, read-only) | `ML_EXIT=0`, `0` errors, `0` warnings, `R=10/10`, `E_eliminated_lean_verified=5`, `16/16` audited symbols zero-axiom | `PROVED` (primitive axioms only) |
