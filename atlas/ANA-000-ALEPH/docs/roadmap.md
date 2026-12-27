# Aleph IR Product Roadmap

AuthorityEffect: None. Revision baseline: `b6cd3b49c135dfc4da343b6476aa842c502682f7`.
Companion historical docs preserved: `aleph_ir_004_architectural_review.md` (historical path, retired/not in current tree), `aleph_ir_004_implementation_roadmap.md` (historical path, retired/not in current tree), [aleph_ir_004_compression_experiments.md](aleph_ir_004_compression_experiments.md), [implementation_status.md](implementation_status.md), [claim_ledger.md](claim_ledger.md), `one.md` (historical path, retired/not in current tree).

Status labels: `PROVED` (Lean-verified with receipt), `CHECKED` (executed finite or implementation test), `ASSUMED` (explicitly stated terms), `CONJECTURE` (unestablished claim), `NOT_RUN` (required execution not performed), `REFUTED` (concrete counterexample supplied).

A result holds only on its stated terms.

## Dependency Graph

```text
M00 (Baseline) -> M01 (Domain/Outcome Contracts) -> M02 (Rust Ingestion/Index) -> M03 (Retrieval)
                                                \-> M04 (Rust Expr DAG & Codec) -> M05 (NF Competition)
                                                                                -> M06 (Obstruction Refinement)
                                                                                -> M07 (Future-Faithful Compression)
                                                                                -> M08 (Verified Generalization)
M02 + M04 -> M09 (Corpus-Scale Deployment C02..C05)
M03 + M08 + M09 -> M10 (LLM-Assisted Discovery & Reuse)
```

Review challenge to Draft 0.1:

- **Re-order note:** Partial `M04` (read-only expression DAG hash-consing + `One.AbsorbedExpr` view) landed alongside `M01` because `ir.Interner` already had a frozen `expr-node-v2` SHA-256 contract, zero Lean/SQLite schema churn, and gave an immediate 17.8x internal speedup on the 58-declaration `Obstruction` export. Full `M04` (replacing `production.py` + `one_codec.py` + `ir.py` codecs with one Rust codec) still depends on `M01` + `M02`.
- **Missing prerequisite in Draft 0.1:** Toolchain reconciliation (`4.33.0` root/Aleph/One vs `4.34.1` Math vs hardcoded `4.35.0` in `verify.py` / `test_evaluate_adversarial.py` / `test_schemas_e2e.py` / `test_verify_obstruction_refine.py`) and Windows CRLF line-ending protection for `pilot/evidence/*.tsv` block a clean green `M00` baseline on Windows.
- **Hidden duplicate owner:** `AlephCore/DifferentialAudit/FutureKernel.lean` (2,190 lines) remains in the tree despite `AlephCore/Future.lean` (2,774 lines) stating it is deleted once landed. `aleph_ir/transport_ir.py` (1,965 lines) is also absent from `ALEPH_IR_004_*`.

## Milestones

### M00 — Reproducible Baseline (`CHECKED` with recorded blockers)

- **Inputs:** `omega_engine/alephir/`, `src/alephir/`, `fm/lean/Aleph/Core/` (migrated from historical `atlas/ANA-000-ALEPH/lean4/AlephCore/`, retired 2026-12-27), `fm/lean/Aleph/` (1,102 `.lean` files, 802 `.olean` files under `v4.33.0`), `fm/lean/Math/` (200,833 `.lean` files under `v4.34.1`).
- **Outputs:** Executed test inventory, 58-declaration `Aleph.«0.0.0.0.3.Obstruction»` JSONL baseline, `benchmarks.jsonl` rows, defect list.
- **Mathematical obligations:** Reuse existing `AlephCore/Core.lean`, `AlephCore/AlephIR.lean`, `ComponentBoundary.lean`; no new axioms or `sorry`.
- **Implementation owners:** Existing Python (`omega_engine/alephir/aleph_ir/`), Rust (`src/alephir`), Lean (`AlephCore/`, `fm/lean/Aleph/`).
- **Tests:** `src/alephir` unit tests, `tests/run_regression.py`, targeted sequential batches across all `omega_engine/alephir/tests/*.py`.
- **Acceptance criteria:** Every existing test executed and accounted for; reproducible C00 export recorded; zero concealed failures.
- **Actual results:**
  - `src/alephir`: 3/3 baseline tests PASS (now 10/10 after bounded slice).
  - `Aleph.«0.0.0.0.3.Obstruction»` export via Lean `4.33.0` + `ExportIR.lean --include-proofs`: exit 0, 58 declarations, 5 omitted, `truncation=false`, 236,503 bytes, 12,971 expr nodes, 3,434 unique DAG nodes.
  - `run_regression.py`: 13 PASS / 3 FAIL / 5 SKIP (CRLF mismatch on `pilot/evidence/*.tsv`; LF bytes match `reproduction_manifest.json` SHA-256 exactly; 4 external baseline artifacts absent).
  - Targeted Python batches (all `tests/test_*.py` files covered): 3 failures (`test_toolchain_mismatch_fixture`, `test_equal_defs_exact_structural`, `test_end_to_end` — all hardcoded `4.35.0` vs active `4.33.0`) + 1 failure (`test_manifest_labelling_and_recorded_environment` — `unresolved_modules=['Init']` on Windows).
- **Outstanding blockers:** (1) `.gitattributes` `-text`/LF rule for `pilot/evidence/*.tsv`, (2) toolchain parametrization for `4.33.0`/`4.35.0` tests and `verify.py:TOOLCHAIN_LABEL`, (3) Windows `Init` resolution in `compute_env_digest`, (4) missing `~/workspace/aleph_ir/work/baseline/run` artifacts for strict manifest replay.

### M01 — Domain and API Contracts (`CHECKED` partial slice; full schema `NOT_RUN`)

- **Inputs:** M00 inventory and `AlephCore/Core.lean`, `AlephCore/AlephIR.lean`, `aleph_ir/schemas.py`, `aleph_ir/transport_ir.py`, `src/alephir/src/outcome.rs`.
- **Outputs:** Frozen `MathematicalOutcome<T>` + `EngineError` envelope (`aleph_ir.engine_result/v1`), exit-code table (`0/10/11/12/13/2`), unified `Declaration` / `Expression` / `Obstruction` / `Demand` / `Residual` / `Certificate` / `CorpusSnapshot` contract mapped to existing Lean & Python types.
- **Mathematical obligations:** Keep syntactic identity, structural equality, definitional equality, propositional equivalence, demand-relative equivalence, future equivalence, and reconstructibility disjoint; keep `EngineError` disjoint from `Obstructed`/`Refused`/`Unresolved`/`BudgetExhausted`.
- **Implementation owners:** `src/alephir/src/outcome.rs`, `omega_engine/alephir/aleph_ir/engine_client.py`, `aleph_ir/schemas.py` (reference).
- **Tests:** `outcome::tests::outcome_exit_codes_are_distinct`, `tests.test_rust_engine_parity`.
- **Acceptance criteria:** Versioned JSON schema agreed by Jeremy and ChatGPT; Python controller decodes all 5 outcome variants + `EngineError` with zero fallback.
- **Actual results:** `outcome.rs` + `engine_client.py` implemented and `CHECKED` (10/10 Rust tests, 4/4 parity tests). Remaining `Declaration`/`Demand`/`Certificate`/`CorpusSnapshot` structs await approval.
- **Outstanding blockers:** Approval of minimal domain model and `aleph_ir.engine_result/v1` envelope; resolution of `ExportIR.lean` FNV-1a-64 vs `export_receipt.py` SHA-256 receipt mismatch.

### M02 — Rust Ingestion and Indexing (`NOT_RUN`)

- **Inputs:** M01 contracts, `aleph_ir/inventory.py`, `aleph_ir/corpus.py`, `aleph_ir/index.py`, `ExportIR.lean`.
- **Outputs:** Rust inventory scanner (preserving structured quoted `canon_module`), streaming JSONL + receipt validator (`dep-fp/v1`, explicit cycle/incomplete flags, duplicate path retention on `ambiguous`), SQLite schema v4+ writer/reader.
- **Mathematical obligations:** `canon_module` preserves quoting (`A.«B.C» ≠ A.B.C`); unresolved/ambiguous/truncated closures stay `incomplete` with empty certificate; `Active(e) => Active(src) ∧ Active(dst)`.
- **Implementation owners:** `src/alephir` (new `inventory`, `ingest`, `store` modules).
- **Tests:** T01, T02, T04, T13, T14 (reusing `test_ir003_inventory.py`, `test_ir003_index.py`).
- **Acceptance criteria:** Parity with Python on C00/C01, explicit ambiguous-module & cycle handling, resumable two-pass invalidation, bounded memory.
- **Actual results:** `NOT_RUN` (only JSONL streaming DAG ingestion slice exists in `src/alephir/src/expr.rs`).
- **Outstanding blockers:** M01 contract approval; receipt hash alignment (`sha256` vs `fnv-1a-64`).

### M03 — Mathematical Retrieval (`NOT_RUN`)

- **Inputs:** M02 index, `aleph_ir/detect.py`, `aleph_ir/evaluate.py`, `aleph_ir/index.py`.
- **Outputs:** Non-quadratic candidate indexes (exact class, signature `type_key`/`skeleton_key`, rare-subterm posting list with `max_df` cutoff, typed law profile) + precision/recall/ranking benchmark harness.
- **Mathematical obligations:** Retrieval returns syntactic leads only (`verified_pairs = 0`); bounded search flags `exhaustive=false` and omits pair-object allocation above budget.
- **Implementation owners:** `src/alephir` (retrieval/index) + thin Python query/eval controller.
- **Tests:** T04, T12, T13 (including 1,000-decl hot-bucket fixture without `C(1000,2)` allocation).
- **Acceptance criteria:** Measured precision, recall, hits@10, candidates/query, and latency on C00/C01/C02 with zero false promotions.
- **Actual results:** `NOT_RUN`.
- **Outstanding blockers:** M02 index + adjudicated retrieval query set beyond the 29 pilot pairs.

### M04 — Rust Expression Representation & Unified Codec (`CHECKED` partial DAG slice; full codec `NOT_RUN`)

- **Inputs:** M01 contracts, `ir.py:Interner`, `production.py:_dag_archive`, `one.py:Archive`, `one_codec.py`.
- **Outputs:** Single canonical Rust DAG + pack/unpack codec replacing the 3 separate Python codecs (`ir.py`, `production.py`, `one_codec.py`), keeping exact `expr-node-v2` content keys.
- **Mathematical obligations:** Exact round-trip reconstruction for all admitted `ExportIR` tags; `NodeKeyCollision` refuses silent merge; `One.AbsorbedExpr` residual nodes stay exact.
- **Implementation owners:** `src/alephir/src/expr.rs` (extended with pack/unpack).
- **Tests:** T03, T04, T05, T13.
- **Acceptance criteria:** 0 reconstruction failures on C00/C01/C02; beats or matches both `production.py` (`dag-strings`) and `one_codec.py` on raw and zlib bytes (fixing `one_codec`'s 2.31x zlib regression).
- **Actual results:** Read-only hash-consing + `expr-node-v2` SHA-256 + `One.AbsorbedExpr` view + reconstruction check implemented and `CHECKED` on 58-decl `Obstruction` export (17.8x internal speedup, 100% key parity). Binary/pack codec `NOT_RUN`.
- **Outstanding blockers:** Select canonical archive wire format (decisions.md D004).

### M05 — Comparative Normal-Form Experiments (`NOT_RUN`)

- **Inputs:** M04 codec, identical C00/C01/C02 corpora and preservation contracts, `aleph_ir_004_compression_experiments.md`.
- **Outputs:** Controlled comparison of NF00 (raw ExportIR), NF01 (hash-consed DAG), NF02 (binder-normalized), NF03 (typed anti-unification), NF04 (demand-relative), NF05 (future-faithful), NF06 (Lift/Forget IR).
- **Mathematical obligations:** Denominator charges generator + parameters + dictionary + adapters + certificates + residuals; zero incorrect merges under declared demand.
- **Implementation owners:** `src/alephir` + Python experiment runner.
- **Tests:** T03, T05, T06, T07, T09, T10, T13.
- **Acceptance criteria:** Complete comparison table in `benchmarks.jsonl` on identical corpus/toolchain/demands.
- **Actual results:** Baseline NF00 vs NF01 (`ir.Interner`, `ball-nf/v1`, `one.dag/v1`) measured on 58-decl `Obstruction`; NF02–NF06 `NOT_RUN`.
- **Outstanding blockers:** M04 codec.

### M06 — Obstruction-Driven Refinement (`NOT_RUN`)

- **Inputs:** M05, `aleph_ir/obstruction.py`, `aleph_ir/refine.py`, `distinctions/cp2/{quotient,checker}.py`, `AlephCore/Core.lean`.
- **Outputs:** Rust obstruction search + partition refinement + independent witness checker with explicit refusal/cost/label separation.
- **Mathematical obligations:** Coarsest stable refinement on finite carriers (`≤ |X| - b₀` strict passes); shortest separating word per split; empty/singleton/partial-transition policies explicit.
- **Implementation owners:** `src/alephir` + Lean owners (`AlephCore/Core.lean`, `AlephCore/Future.lean`).
- **Tests:** T06, T07, T08, T09.
- **Acceptance criteria:** Parity with `obstruction.py`, `refine.py`, and `cp2/checker.py` (654 systems / 7,425 assertions or equivalent corpus).
- **Actual results:** `NOT_RUN`.
- **Outstanding blockers:** M01, M04.

### M07 — Future-Faithful Compression (`NOT_RUN`)

- **Inputs:** M06, `AlephCore/Future.lean`, `AlephCore/AlephIR.lean` (`IR3Automaton`), `AlephCore/DifferentialAudit/RegressionControls.lean`.
- **Outputs:** Rust `FutureTable` engine with exact rational (`num-rational`) costs, refusal-only and cost-only distinctions, and separating continuations.
- **Mathematical obligations:** Exact `Rat`/`Int` arithmetic; no merge across label/refusal/enabled-cost/continuation differences; disabled costs remain inert; `countdown` sharpness preserved.
- **Implementation owners:** `src/alephir` + `AlephCore/Future.lean`.
- **Tests:** T05, T06, T09, T10, T11.
- **Acceptance criteria:** Zero incorrect merges on admitted finite test domain; differential parity with `AlephCore/Future.lean` `#guard`/kernel controls.
- **Actual results:** `NOT_RUN`.
- **Outstanding blockers:** M06; Lean reconciliation of `AlephCore/Future.lean` vs `AlephCore/DifferentialAudit/FutureKernel.lean`.

### M08 — Verified Mathematical Generalization (`NOT_RUN`)

- **Inputs:** M05–M07, `aleph_ir/generalize.py`, `verify.py`, `ExportIR.lean --env-query`, Experiments A/B/C.
- **Outputs:** Rust first-order/typed anti-unification + certificate generator + Lean replay batch verifier (isolated per-batch `Trial.lean`/`Checked.lean` so one failure never drops siblings).
- **Mathematical obligations:** Capture-avoiding substitutions; unresolved hole types stay unresolved; `sorryAx`/`Lean.ofReduceBool` demote; `env_digest` stays labelled partial fingerprint.
- **Implementation owners:** `src/alephir` + Lean verifier adapter.
- **Tests:** T06, T07, T11.
- **Acceptance criteria:** Verified reusable abstractions with Lean replay receipts and axiom audits.
- **Actual results:** `NOT_RUN`.
- **Outstanding blockers:** M05, M06; `verify.py` batch isolation and toolchain alignment.

### M09 — Corpus-Scale Deployment (C02–C05) (`NOT_RUN`)

- **Inputs:** M02, M04, existing compatible `.olean` caches (`fm/lean/.lake` 802 Aleph `.olean`s; separate Math build when present).
- **Outputs:** Bounded, resumable, shard-scheduled pipeline covering inventory at C02 (~1,102), C03 (10,000), C04 (50,000), C05 (~200,833 Math + 1,102 Aleph), keeping inventory/artifact/extraction/index/verification coverage separate.
- **Mathematical obligations:** No cross-version `.olean` mixing; explicit omitted-work records for unextracted shards; no full-corpus Lake build required.
- **Implementation owners:** `src/alephir` + Python shard scheduler.
- **Tests:** T01, T02, T13, T14.
- **Acceptance criteria:** Kill/resume recovery verified at C03/C04; bounded memory and disk enforcement; honest coverage denominators at C05.
- **Actual results:** `NOT_RUN`.
- **Outstanding blockers:** M02, M04.

### M10 — LLM-Assisted Mathematical Discovery and Reuse (`NOT_RUN`)

- **Inputs:** M03 retrieval, M08 verified abstractions, M09 corpus index, provider adapters via repo-local env vars (no secrets logged).
- **Outputs:** Controlled benchmark comparing LLM discovery with Aleph retrieval/reuse vs raw Lean source prompts on identical problem sets.
- **Mathematical obligations:** Every LLM-proposed equivalence or generalization passes Rust checks + Lean replay before reuse.
- **Implementation owners:** Python orchestration/provider adapters + Rust engine + Lean verifier.
- **Tests:** T11, T12, T15.
- **Acceptance criteria:** Measured token/cost/latency delta and verified reuse rate with zero unverified promotions.
- **Actual results:** `NOT_RUN`.
- **Outstanding blockers:** M03, M08, M09.

---

## Iteration 003 Update (2026-12-18, base `b6045bea8b`, Lean `4.33.0`, Python `3.12.10`, Rust `1.99.0`)

- **M00 (Baseline) — `AMBER` (improved):**
  - Pilot regression CRLF fixed via `pilot/evidence/.gitattributes` (`*.tsv text eol=lf`): `run_regression.py` now `pass=16 fail=0 skip=5` (exit `0`).
  - Windows `Init` resolution bug diagnosed & fixed in `aleph_ir/verify.py:compute_env_digest` (elan shim fallback to `lean --print-libdir`): `TestEnvPartialFingerprint` `5/5 OK`.
  - `verify.py` now emits `[toolchain-matched]` on `4.33.0` instead of unconditional `[toolchain-upgraded]`.
  - R09 fixed: 3 compiler identity tests (`test_evaluate_adversarial.py`, `test_verify_obstruction_refine.py`, `test_schemas_e2e.py`) now compare reported identity to actual `lean --version` output.
  - R10 diagnosed (not modified): `code/rust/checks/normal_forms` (historical path, retired/not in current tree) `7/8`; `naming_rule.json` hash mismatch stems from commit `1e7e55c620` editing `summary` (`normal_forms/` → `omega_engine_normal_forms/`) without updating `MANIFEST.json` (plus Windows CRLF checkout). Parent commit `1e7e55c620^` LF bytes hash exactly to `9aaef8ed...`.
  - Remaining M00 blockers: 5 missing external pilot baseline artifacts (`$ALEPH_BASELINE_RUN`), full Python suite not re-run sequentially, `normal_forms` stale manifest hash, fresh `AlephCore/` `lake build` + axiom audit (`One.olean` present; 0 `sorry`/`admit`/`axiom` declarations in source grep).
- **M01 (Domain/Outcome Contracts & Witness Replay) — `AMBER` (hardened & replayed):**
  - `ObstructionWitness` binds `input_digest`, `representation_version`, `observation_contract`, `demand`, `obstruction_class`, `left_node_key`, `right_node_key`.
  - Added independent `aleph-ir verify-witness --input <corpus.jsonl> --witness <witness.json>` checking digest, contracts, distinct node structures, equal `One.AbsorbedExpr` reports, and exact round-trip reconstruction (`establishes: "structural-fiber-collision-only"`, `proves_mathematical_inequivalence: false`).
  - Hardened resource budgets with pre-allocation `read_bounded_line` (`max_record_bytes`), in-traversal cooperative `max_time_ms`, `max_scalar_bytes`, `max_expr_visits`, `max_expr_depth`, and `max_output_bytes`.
- **M02 (Persistent Rust SQLite Ingestion) — `CHECKED` (C00 + C01 verified):**
  - Implemented `src/alephir/src/store.rs` using offline-cached `libsqlite3-sys 0.30.1` (`bundled`), `SCHEMA_VERSION = 4` compatible with `aleph_ir/index.py` plus additive `corpus_snapshot` table.
  - Verified exact differential parity vs Python `ir.py` & `index.py` on **C00** (58 decls, 2,072 expr nodes) and **C01** (10 real Aleph modules, 660 decls, 16,189 expr nodes): `EXACT_MATCH` on `exact_key`, `type_key`, `skeleton_key`, `head_constant`, and `expr_node` counts.
  - Verified interrupted ingestion (`--max-decls`) followed by restart yields identical logical corpus to uninterrupted ingestion on both C00 (interrupt at 20) and C01 (interrupt at 200).
- **M03.0 (Exact Mathematical Retrieval) — `CHECKED` (C00 + C01):**
  - Added `aleph-ir query` (`--name`, `--module`, `--contains`, `--exact-key`, `--type-key`, `--kind`, `--limit`) and `aleph-ir inspect` (round-trip DAG reconstruction check).
  - Updated `tests/fixtures/retrieval_query_set_v1.jsonl` with real C01 declaration identities (9/10 concepts populated; Q08 Lawvere diagonal pending C02; `adjudication_status: provisional-pending-human-review`).
- **Next slice:** Export and benchmark **C02** (100 compatible Aleph modules), optimize prepared-statement reuse in `store.rs`, measure peak Rust RSS across C00/C01/C02, and complete human adjudication of `retrieval_query_set_v1.jsonl` before advancing H03 retrieval experiments.

---

## Iteration 004 Update (2026-12-18, base `b6045bea8b`, Lean `4.33.0`, Python `3.12.10`, Rust `1.99.0`)

- **R12 (SQLite safety boundary & optimization) — `CHECKED`:**
  - `rusqlite` unavailable in offline Cargo cache; retained minimal `libsqlite3-sys 0.30.1` (`bundled`) wrapper scoped strictly to `src/alephir/src/store.rs`.
  - Added `i32::try_from(val.len())` guard on `bind_text`, RAII `TxGuard` rollback on drop, `Stmt::reset` + prepared-statement reuse for hot `expr_node`/`declaration` statements, and documented safety invariants.
  - Separated storage schema (`PRAGMA user_version = 4`), expression representation (`expr-node-v2`), and corpus contract (`export-ir-v1`) in `corpus_snapshot`.
  - Prepared-statement reuse speedup vs Iteration 003: C00 `149.09 → 114.01 ms` (`1.31×`), C01 `1,169.14 → 679.50 ms` (`1.72×`, `3.09×` vs Python).
- **R13 (Cross-language DB compatibility) — `CHECKED`:** `tests.test_store_compat_and_recovery` `4/4 OK` (0 warnings): Python→Rust read/append, Rust→Python read/append/invalidate (`stale=0` respected), distinct `module_build_id` provenance preserved, incompatible `user_version=2` refused.
- **R14 (`normal_forms` manifest) — `CHECKED`:** Restored authenticated `naming_rule.json` from `1e7e55c620^` (exact SHA-256 `9aaef8ed...`), added `contracts_json/.gitattributes` (`*.json text eol=lf`), normalized 120 CRLF JSONs to LF without modifying `MANIFEST.json`. `cargo test --offline -p normal_forms` exit `0` (`contracts_catalog` `8/8`).
- **R15 (Real-process crash recovery) — `CHECKED`:** `proc.kill()` mid-stream at early (`35`) and mid (`180`) transaction boundaries across 400 declarations; restart yields exact logical corpus, `PRAGMA integrity_check=ok`, and empty `foreign_key_check`.
- **Fresh `AlephCore/` Lean build & axiom audit — `CHECKED` (`PROVED` in `AlephCore/`):** `lake build AlephCore` exit `0` (`16/16` jobs), `380` `#print axioms` lines audited, `0` `sorryAx` / `ofReduceBool` / `ofReduceNat` / `trustCompiler` (`113` use `Classical.choice` + `propext`/`Quot.sound`).
- **C02 Scaling (100 req / 99 emitted, 7,185 decls, 26.8 MB) — `CHECKED`:**
  - Found & fixed real-world JSON nesting depth `131` (exceeding `serde_json` default `128`) on `PontryaginResidualDualProgramme.IntegralRefinementC3C6.instDecidableEqScopeBoundary.decEq` via linear-time `parse_json_bounded` (`max_depth=2048`, capped by `budget.max_expr_depth`).
  - `183,519` unique DAG nodes / `1,181,840` expr visits (`6.44×` sharing), `PeakWorkingSetSize = 216.83 MB`, `20.95 s` Rust vs `37.28 s` Python (`1.78×`), `10.58 ms` query median, `EXACT_MATCH` counts, `integrity_check=ok`. C03 (~687 modules) deferred to Iteration 005 (`NOT_RUN`).
- **H03 Comparative Retrieval (`RET00–RET04`, PROVISIONAL on C02):**
  - `RET01` lexical BM25 (`mrr=0.6750`, `hits@10=0.80`, `p@10=0.18`) outperformed `RET04` (`mrr=0.4776`, `hits@10=0.80`, `p@10=0.15`) overall, while `RET04` uniquely solved `Q01` (`witnessed_distinction`, `0.3333` vs `0.0` for all others) and achieved `0.00` misleading@10 (vs `0.10` for `RET00`/`RET01`).
- **Hypothesis Ledger:**
  - `H01` (Rust performance): Supported on C00/C01/C02 (`2.23×` / `3.09×` / `1.78×` end-to-end ingest).
  - `H02` (Structural sharing): Supported on C00/C01/C02 (`3.65×` / `4.11×` / `6.44×` visits/unique).
  - `H03` (Reduced presentations improve retrieval): **MIXED / PROVISIONAL** (BM25 leads MRR; mechanism features win on Q01 and misleading-hit avoidance; pending human adjudication).
  - `H04` (Obstruction-driven refinement improves abstraction): **UNTESTED** (first-order `generalize.anti_unify` refused all 28 cross-theorem pairs; binder/head abstraction needed).
  - `H05` (Verified reuse reduces LLM cost): **UNTESTED**.

---

## Aleph IR V0 Update & Remaining-Obligation DAG (2026-12-19, base `9d7f1dc59d`)

Completed in V0:

- Native Lean `4.33.0` executable `omega_engine/alephir/lean/.lake/build/bin/aleph-demand-check.exe` (proved soundness/completeness lemmas, zero `sorry`).
- Canonical Aleph consolidation: `fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean` (`[propext, Quot.sound]`).
- `detect.py` single-pass `_normalized_subterms_fast` (`3.15×` faster / `4.32×` lower RAM on C00; C01 `5.06 s`; `79/79` tests).
- Typed LLR `OccurrenceSelection` (`aleph_ir/llr.py`), operational Omega compression (`aleph_ir/omega_compress.py`), and zero-NULL PG/DAG staging bridge (`aleph_ir/pg_dag_bridge.py`).
- Full `fm/lean/Aleph` inventory (`1,106` `.lean`, `802` `.olean`, `613` complete closures, `12.4 s`) + 20-file incremental invalidation (`10` stale / `10` untouched).
- **C03 full precompiled Aleph ingestion:** `802` shards → `55,060` declarations, `1,093,269` unique DAG nodes, `6,830,123` visits (`6.25×` sharing), `129.25 s`, `1.26 GB` Peak RSS, `600.7 MB` DB, `20.52 ms` query, `quick_check=ok`, `0` FK violations.

### Remaining-Obligation DAG

| Obligation | Obstruction | Existing Mechanism | Missing Mechanism | Dependencies | Smallest Next Implementation | Acceptance Criterion |
| --- | --- | --- | --- | --- | --- | --- |
| **O1: Human H03 adjudication** | Agent type-checked `retrieval_query_set_v1.jsonl` (`pending-human-signoff`); `Q08` has 0 true Lawvere theorems in C02 | `retrieval_query_set_v1.jsonl` + `retrieval_eval.py` (`RET00`–`RET05`, deduplicated) | Jeremy/ChatGPT sign-off + C03/Math search for Q08 + tune hybrid BM25/mechanism weights | C02/C03 SQLite DB | Human review of Q01–Q10 labels | Signed-off labels + verified MRR/Hits@10 |
| **O2: Bounded-memory C03+ ingest** | **RESOLVED (`CHECKED`):** `77.36 MB` Peak RSS (`16.32×` reduction from `1,262.66 MB`), `115.31 s` (`1.12×` faster) | `src/alephir/src/store.rs` (per-decl interner, `KEY_CACHE_LIMIT=32_768`, `last_insert_rowid()`) | — | — | Completed | Peak RSS `< 300 MB` + exact C03 parity (`55,060` decls / `1,093,269` nodes) |
| **O3: Binder/head-aware generalization** | First-order `generalize.anti_unify` refused `28/28` cross-module C02 pairs | `aleph_ir/generalize.py` + `detect.py` law hits | Binder-telescope normalization & head-abstraction templates | C03 DB | Prototype `anti_unify_telescope` on `Obstruction` ↔ `DistinctionTransports` pairs | Produces replayable Lean template for ≥1 cross-module pair |
| **O4: C04/C05 scaling (`Math` 201k files)** | `2,135`-file `Math/Algebra` (`4.34.1`) read-only inventory **DONE** (`4.82 s`, `442.6 files/s`, `0` ambiguous/dup) | `aleph_ir/inventory.py` + `ExportIR.lean --pairs` | Per-package toolchain dispatch & 10k→50k shard runner | O2 (done) | Scale read-only inventory to `10,000`-file `Math` shard | Complete status distribution without cross-toolchain `.olean` mixing |
| **O5: Live PG/DAG sync adapter** | Staging bridge is read-only JSON only | `aleph_ir/pg_dag_bridge.py` + `05_postgresql_architecture_and_sync.md` | Transactional staging loader gated by human approval | O1 + explicit user auth | Dry-run COPY validator against a scratch PG schema | Zero-NULL ingest + `vector_similarity_is_lead_only=True` verified |
| **O6: `AlephCore/` + `Aleph` proof-body extraction** | C03 omitted proof bodies (`proof_body_policy=omitted`) | `ExportIR.lean --include-proofs` | Budgeted proof-body export & replay harness for promoted edges | O2 | Export proof bodies on C00/C01 subset and verify witness replay | Zero false promotions on `checked_edge` replay |

---

## Dual-Vertical Convergence Update (2026-12-19, base `507f8c641d`)

Completed slices (details in `reconstruction_experiment_001.md` (historical path, retired/not in current tree)):

- **Vertical A (Ingestion, dependencies, & structural signatures — `CHECKED`):**
  - `.olean.private` merge + `--max-body-nodes` in `lean/ExportIR.lean` verified on `v4.36.0` (`M01-Mathlib`: `16,962` decls, `12,750` `theorem`, `0` misclassified `axiom`s) and `v4.33.0` (`C01-proofs`: `737` theorem bodies, `5/5` round-trips).
  - Additive `decl_dep` + `decl_structural_sig` tables (`user_version=4`), `analyze-families`, and `deps` queries in `src/alephir` + `engine_client.py` (`cargo test` `19/19`, `test_dual_vertical_v1` `3/3`).
  - `C03-clean` (`698` live `.olean`s, `158` orphans excluded): `63,619` decls, `597,437` dep edges, `77.91 MB` Peak RSS, `pi`-peeling head coverage `4.17×` (`9,642 → 40,190`).
  - `I04-Math-10k` (`v4.34.1`, read-only source inventory): `11,582` `.lean` files across `8` roots (`232.4 files/s`, `0` ambiguous/dup, `121` complete closures).
- **Vertical B (Flat Lean reconstructions & non-destructive B6 ledger — `PROVED` on bounded models):**
  - `fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean` (`9/11` zero-axiom, `2/11` `[propext]`) and `0.0.0.0.0.PreMark.lean` (`4/4` zero-axiom).
  - `fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean`: `20/20` constructions (`R01`–`R20`) across 14 subjects (`36/45` zero-axiom, `9/45` `[propext]`/`[Quot.sound]`, `0` `sorry`, `0` `Classical.choice`).
  - Non-destructive Section B6 elimination/absorption audit ledger grounded in disk census (`1,108` `.lean` files in `fm/lean/Aleph/`, `141` Aleph + `17` One stale orphan `.olean`s).

### Remaining Open Items

1. **Iterative `ExportIR.lean` traversal (`OPEN`):** Eliminate Windows stack overflow `0xC0000005` on `3/6` `M01-Mathlib` batches (`154/275` emitted) and re-run `M01-Mathlib` to `275/275` modules.
2. **Lean proof-replay promotion for `coercion_stripped_key` clusters (`OPEN`):** Promote sampled `Group`/`AddGroup` dual clusters from `structural-lead-only-not-equivalence` to replayable Lean transport proofs.
3. **Human sign-off on B6 cleanup & `O1` (`OPEN`):** Authorize removal of `158` stale orphan `.olean` build artifacts, consolidation of duplicate `D2`/`S2` and `Report`/`Demand` definitions, and final sign-off on `retrieval_query_set_v1.jsonl`.
4. **Foundational boundaries (`OPEN`):** Constructive derivation of `PreMark.Read` host-type quantification from bare `MinusOne.Confrontation` (`R02`); non-eliminable `IR-2` additive/coboundary structure (`r18_same_kernel_diff_image`); infinite/Hilbert-space terms outside finite `CoordVec`.

### PR #1559 Review Repairs Completed (2026-12-19)

- **DV-01 (`CHECKED`):** `readModuleDataParts` fix in `ExportIR.lean` resolves `0xC0000005`; `M01-Mathlib-fixed` completed `272/272` modules (`export_complete=true`, `0` failed batches, `0` dropped lines, `0` misclassified `axiom`s).
- **DV-02 (`CHECKED`):** Added A03 completeness receipts, A04 idempotent `backfill_deps_and_sigs`, A05 `resolved`/`stale`/`external_or_missing` dep status counts, A06 adversarial capture/collision tests (`cargo test` `24/24`), and A07 per-process RSS reporting.
- **DV-03 (`CHECKED`, structural only):** Mechanical anti-unification across `4,026` external `Mathlib.Algebra.Group.*` theorems produced `K=340` templates, `R=742` (`C_R=0.1843`, `C_F=2.1824`, `1.911×` net byte ratio counting `template+params`, `E_eliminated_lean_verified=0`).
- **DV-04 / DV-05 (`OPEN`):** Replay Lean proofs for sampled `DV-03` dual clusters to move `E_eliminated_lean_verified > 0`, and migrate surviving constructions out of benchmark `0.0.0.0.8.GenerativeReconstruction.lean` into their earliest justified Aleph DAG positions.

### DV-04 / DV-05 Progress (2026-12-19)

- **DV-03 Lean `v4.36.0` replay (`PROVED` on 5 sampled clusters):** `N=30` real `Mathlib.Algebra.Group.*` theorems (`inv_inv`/`neg_neg`, `add_comm`/`mul_comm`, `zero_add`/`one_mul`, `inv_one`/`neg_zero`, `add_zero`/`mul_one`), `K=5` minimal templates, `R=30`, **`E_eliminated_lean_verified = 25`**, `0` axioms on all `16` audited symbols, plus negative control `neg_control_list_append_not_comm`. Scope: one-law dual-notation + hierarchy re-exports parameterized by operator and law hypotheses.
- **DV-05 first migration slice (`PROVED`):** Migrated `R14`/`R16` `PairQuotient` out of benchmark `0.0.0.0.8.GenerativeReconstruction.lean` to flat canonical address `fm/lean/Aleph/0.1.1.0.1.PairQuotient.lean` (`PQ_EXIT=0`, `.olean` built, `0` warnings, `0` `sorry`, `0` `Classical.choice`, `[propext, Quot.sound]` max).
- **Remaining migration plan from `0.0.0.0.8.GenerativeReconstruction.lean`:**
  - `R01`/`R02`/`R03` → already owned by `0.0.0.0.0.{MinusOne,PreMark,Mark}` & `0.0.0.0.1.Relation`
  - `R04`/`R07`/`R10`/`R20` → already owned by `0.0.0.0.3.Obstruction`, `0.0.0.0.4.Refinement`, `0.0.0.0.7.CriterionRetention`
  - `R09` → merge fixed-point-free separation into `0.4.4.0.67.InvolutionPrimitiveTrial`
  - `R13`/`R15` → place minimal `MonoidPresentation` / `GroupPresentation` flat under `0.1.1.0.*` once authorized
  - `R17`/`R18`/`R19` → reconcile with `0.4.1.13.10.CochainBoundary` and `1.1.0.0.100–112.Lggr*`
- **DV-03 multi-law derived replay (`PROVED`):** `N=10` real `Group`/`AddGroup` theorems (`mul_inv_cancel_right`/`add_neg_cancel_right`, `inv_mul_cancel_right`/`neg_add_cancel_right`, `mul_inv_cancel_left`/`add_neg_cancel_left`, `inv_mul_cancel_left`/`neg_add_cancel_left`, `mul_inv_rev`/`neg_add_rev`), `K=5` primitive-axiom derived proofs (`ML_EXIT=0`, `0` warnings, `0` axioms on all `16` audited symbols, **`E_eliminated_lean_verified = 5`**; combined DV-03 replay total: `N=40`, `K=10`, **`E_eliminated_lean_verified = 30`**).
