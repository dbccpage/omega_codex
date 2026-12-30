# Aleph IR Architectural Decisions

AuthorityEffect: None. Baseline commit: `b6cd3b49c135dfc4da343b6476aa842c502682f7`.

## D001 — Python/Rust boundary: versioned subprocess CLI first, PyO3 deferred

- **Decision:** Use the `aleph-ir` binary with JSONL/JSON stdin/file input and `aleph_ir.engine_result/v1` JSON stdout + typed exit codes (`0/10/11/12/13/2`).
- **Evidence:** On the 58-declaration `Aleph.«0.0.0.0.3.Obstruction»` export, median full subprocess round-trip is **30.940 ms** vs **20.229 ms** internal Rust (~10.7 ms spawn + JSON IPC overhead) and **455.871 ms** combined Python (`14.7x` end-to-end speedup). Zero C-ABI coupling across Python `3.14.2` vs documented `3.12`. Crash/OOM isolation comes free.
- **Revisit trigger:** M09 profiling showing subprocess spawn/framing overhead exceeds 10% of wall time on batched C03/C04 workloads.

## D002 — Extend `src/alephir`; keep `code/rust/checks/normal_forms` (historical path, retired/not in current tree) separate

- **Decision:** Grow `src/alephir` (`aleph-ir`) as the single Aleph IR computational engine. Do not create a parallel crate.
- **Context:** `code/rust/checks/normal_forms` (historical path, retired/not in current tree) is a separate Rust port of the `simplex-normal-forms` (`smplx.nf.contract.v0`) contract checker reading `dag/derivations/10_snf_retirement/contracts_json/` (present on disk). It validates YAML/JSON normal-form contracts, cochain/BQNF rules, and `NFKernelSpec` — not Lean `ExportIR` expression DAGs.
- **Follow-up:** Keep a thin contract bridge (as proposed in `aleph_ir_004_implementation_roadmap.md` Slice 5) rather than merging the two crates prematurely.

## D003 — Separate `MathematicalOutcome<T>` from `EngineError`

- **Decision:** Adopt `Result<MathematicalOutcome<T>, EngineError>` with five mathematical outcomes: `Accepted`, `Obstructed`, `Refused`, `Unresolved`, `BudgetExhausted` (CLI exits `0, 10, 11, 12, 13`; `EngineError` exits `2`).
- **Rationale:** Discovering an `One.AbsorbedExpr` fiber collision or hitting `max_nodes` is a valid computational result, never an infrastructure failure.

## D004 — Consolidate three Python DAG interners/codecs into one Rust DAG (pending wire-format choice)

- **Observation:** `omega_engine/alephir/aleph_ir/` currently carries three separate DAG codecs:
  1. `ir.py:Interner` (`expr-node-v2` SHA-256 content keys, used by `index.py` schema v4).
  2. `production.py:_dag_archive` + `_string_table` (`ball-nf/v1`, dictionary + string table + literal fallback).
  3. `one.py:Archive` + `one_codec.py` (`["one.dag", 1]` postorder rule lines + `view_node` fibers).
- **Measured evidence on 58-decl `Obstruction` (236,503 raw JSONL bytes):**
  - `ball-nf/v1`: 122,148 B raw, **14,029 B zlib** (vs 14,379 B raw zlib — 2.4% reduction).
  - `one.dag/v1`: 145,435 B raw, **29,921 B zlib** (vs 12,978 B raw zlib — **2.31x worse** than raw JSONL under zlib!).
- **Decision:** `src/alephir/src/expr.rs` adopts `ir.py`'s `expr-node-v2` content key and `one.py`'s partial `AbsorbedExpr` view for read-only analysis & parity. The canonical compressed wire format (binary DAG / columnar / zstd / dictionary JSON) is **OPEN** for M04/M05 experiments before replacing `production.py` or `one_codec.py`.

## D005 — Assessment of `IR1Packet`, `IR2Packet`, `IR3Automaton`, `IR4Closure` (`AlephCore/AlephIR.lean`)

- **Finding:** These four structures formalize **distinct mathematical mechanisms** with strict separations proved in `AlephCore/Core.lean`, `AlephCore/AlephIR.lean`, and `AlephCore/Future.lean`:
  - `IR1Packet` (report + demand, `Factors`, `O`, `Joint` repair): stateless demand-side quotient/fiber obstruction.
  - `IR2Packet` (additive/differential `Observer` + demand, `forgetToIR1`): strictly stronger than `IR1Packet` (`ir1_strictly_weaker_than_ir2` — cycle lifting witness `d0` vs `d0twice`).
  - `IR3Automaton` (total `step` + `obs`, `Future`; refined by `symbolGame.partialAutomaton` for refusal, and by `AlephCore.Future.FutureTable` for refusal + exact `Rat` cost + label): behavioral/operational continuation equivalence.
  - `IR4Closure` (deductive `Rules` + `stock` + `keep` + `forbid`, `trim_preserves_safety`): syntactic/deductive dependency slicing.
- **Recommendation:** Do **not** collapse these into one flat production struct or force all four into one algorithm. Treat them as four composable typed views over a shared `Declaration` / `ExpressionDAG` substrate: `IR1` = fiber/collision view, `IR2` = algebraic/differential residual record, `IR3`/`FutureTable` = transition/continuation checker, `IR4` = dependency closure slice.

## D006 — Lean toolchain drift (`4.33.0` vs `4.34.1` vs `4.35.0`)

- **Observation:**
  - Root `lean-toolchain`, `fm/lean/lean-toolchain`, `ANA-000-ALEPH/lean4/lean-toolchain` (historical path, retired 2026-12-27; canonical target: `fm/lean/lean-toolchain`), and `production.py:TOOLCHAIN` pin **`4.33.0`** (updated to `v4.35.0` in `fm/lean/lean-toolchain`).
  - `fm/lean/Math/lean-toolchain` pins **`4.34.1`**.
  - `verify.py` (`DEFAULT_LEAN` POSIX path, `TOOLCHAIN_LABEL = "toolchain-upgraded"`), `ExportIR.lean` header comment, `evaluate.py:DEFAULT_TOOLCHAIN`, `reproduction_manifest.json`, and 3 tests (`test_evaluate_adversarial.py:281`, `test_verify_obstruction_refine.py:86`, `test_schemas_e2e.py:323`) hardcode **`4.35.0`**.
- **Defect:** `verify.py` appends `[toolchain-upgraded]` even when running Lean `4.33.0`!
- **Recommendation (awaiting approval):** Read expected toolchain dynamically from `lean-toolchain` / caller flag instead of hardcoding `4.35.0`, and derive `TOOLCHAIN_LABEL` from actual vs pinned version comparison.

## D007 — Windows CRLF checkout breaks `reproduction_manifest.json` raw-byte checks

- **Observation:** `core.autocrlf=true` checks out `pilot/evidence/{results,adjudicated,laws}.tsv` with CRLF (+30, +30, +43 bytes). LF-normalized SHA-256 matches `reproduction_manifest.json` identically on all three files.
- **Recommendation (awaiting approval):** Add `omega_engine/alephir/pilot/evidence/** -text` to `.gitattributes` (or re-verify after `git checkout`) rather than weakening raw-byte verification.

## D008 — Receipt digest mismatch & stale paths & duplicate Lean owner

- **Receipt mismatch:** `ExportIR.lean` emits `artifact_digest` using `fnv-1a-64` (`artifact_digest_alg: "fnv-1a-64"`), whereas `aleph_ir/export_receipt.py` computes `sha256` with no algorithm field. Must standardize (prefer `sha256` on Rust ingest or explicit tagged digest) before M02.
- **Stale paths (historical 2026-12-25 note; retired 2026-12-27):** `ComponentBoundary.lean` was at `atlas/ANA-000-ALEPH/lean4/ComponentBoundary.lean` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/1.3.ComponentBoundary.lean`, as cited in `src/alephir/src/domain/component_boundary.rs`). Repo-root `normal_forms/` no longer exists; YAML contracts now appear under `ANA-001-SN/normal_forms/` and `ANA-004-WDP/normal_forms/` while Rust reads `dag/derivations/10_snf_retirement/contracts_json/`.
- **Duplicate Lean owner:** `AlephCore/DifferentialAudit/FutureKernel.lean` (2,190 lines) remains present even though `AlephCore/Future.lean` (2,774 lines) states the staging file is deleted once landed. Do not delete without Jeremy's explicit instruction.

## D009 — Open decisions requiring Jeremy & ChatGPT approval

1. Standardize toolchain policy (`4.33.0` vs `4.35.0`) and patch the 3 hardcoded `4.35.0` tests + `verify.py:TOOLCHAIN_LABEL`.
2. Approve `.gitattributes` `-text` rule for `omega_engine/alephir/pilot/evidence/**` (and commit policy for `src/alephir/Cargo.lock` with `serde`/`serde_json`/`sha2`).
3. Approve `aleph_ir.engine_result/v1` envelope and `MathematicalOutcome<T>` exit codes as M01 contract.
4. Choose canonical M04 compressed wire format (replacing `ball-nf/v1` and `one.dag/v1`).
5. Decide whether to migrate `ExportIR.lean` receipt digest from `fnv-1a-64` to `sha256` (or retain dual algorithm-tagged verification).
6. Approve prioritizing M02+M03 (Rust inventory/index/retrieval) vs M04 (unified Rust codec) vs M06/M07 (obstruction/future refinement) after M01 sign-off.

## D010 — Bundled SQLite (`libsqlite3-sys 0.30.1`) via RAII wrapper in `src/alephir/src/store.rs`

- **Decision:** Use offline-cached `libsqlite3-sys 0.30.1` (`features = ["bundled"]`) directly behind a minimal RAII wrapper inside `src/alephir/src/store.rs`, changing crate lint from `#![forbid(unsafe_code)]` to `#![deny(unsafe_code)]` with `#[allow(unsafe_code)]` scoped strictly to `store.rs`.
- **Rationale:** Zero external DLL dependency, zero network access, compiles in ~18.8s release, maintains `SCHEMA_VERSION = 4` compatibility with `aleph_ir/index.py`, and keeps `expr.rs` / `outcome.rs` / `lib.rs` strictly safe and SQLite-independent.
- **Note:** On this Windows host `CARGO_HOME` pointed to `C:\Users\a343o\source\repos\.cargo` while `libsqlite3-sys-0.30.1.crate` was cached in `$HOME\.cargo`.

## D011 — Cooperative vs hard resource bounds & witness semantics

- **Decision:** `read_bounded_line` enforces `max_record_bytes` prior to full line allocation. `max_time_ms` and `max_scalar_bytes` are cooperative checks inside `intern_with_budget` (no OS-level hard preemption claimed).
- **Witness scope:** `verify-witness` checks exact input digest, contract fields, distinct structural shapes, equal `One.AbsorbedExpr` reports, and exact round-trip reconstruction. It records `establishes: "structural-fiber-collision-only"` and `proves_mathematical_inequivalence: false`.

## D012 — Resolution status of R09, R10, and Windows `Init`

- **Windows `Init`:** Caused by `elan.exe` shim path lacking sibling `lib/lean`. Fixed in `verify.py:compute_env_digest` by falling back to `lean --print-libdir`.
- **R09:** Compiler identity tests compare reported version/line directly against actual `lean --version` output.
- **R10 (`naming_rule.json`):** Commit `1e7e55c620` edited the `summary` field from `normal_forms/` to `omega_engine_normal_forms/` without updating `dag/derivations/10_snf_retirement/contracts_json/MANIFEST.json` (`1e7e55c620^` LF bytes hash exactly to `9aaef8edc9ef1642b8cc93a5f2c477ba225601ca61c2ba20c97b86ffe97c9de2`). Left unmodified pending owner decision on updating the manifest.
- **Zlib check:** On identical raw UTF-8 LF bytes in both C00 (`10,062` → `9,336`, `-726 B`) and C01 (`103,237` → `95,730`, `-7,507 B`), `zlib.compress(raw, 9)` is strictly smaller than `zlib.compress(raw, 6)`. The earlier anomaly was not reproduced on identical raw bytes.

## D013 — Deep JSON nesting pre-check (`parse_json_bounded`)

- **Finding:** Real C02 Lean declaration `PontryaginResidualDualProgramme.IntegralRefinementC3C6.instDecidableEqScopeBoundary.decEq` has JSON nesting depth `131`, exceeding `serde_json`'s default limit `128`.
- **Decision:** Keep a linear-time string/escape-aware bracket-depth guard (`parse_json_bounded`, default `max_depth = 2048`, capped by `budget.max_expr_depth`) before invoking `serde_json::Deserializer` with `unbounded_depth`.

## D014 — Version separation & `module_build_id` identity semantics

- **Decision:** Explicitly record `storage_schema` (`PRAGMA user_version = 4`), `representation_version` (`expr-node-v2`), and `corpus_contract_version` (`export-ir-v1`) in `corpus_snapshot`.
- **Finding:** Python `index.py` qualifies declaration uniqueness by `COALESCE(module_build_id, 0)`. Rust always populates a `module_build` row, so cross-engine duplicate detection requires matching `(module, package, source_sha256, checked_toolchain)` provenance.

## D015 — Provisional H03 result: lexical BM25 vs typed mechanism signatures

- **Evidence (C02, 7,185 decls, 10 provisional queries):** `RET01` BM25 led MRR (`0.6750` vs `0.4776`), while `RET04` uniquely solved `Q01` (`witnessed_distinction`) and had `0.00` misleading@10. `generalize.anti_unify` refused all 28 cross-theorem pairs in the projection-obstruction experiment.
- **Decision:** Keep `RET04` experimental in Python until human adjudication of `retrieval_query_set_v1.jsonl` completes and binder/head-aware generalization is designed. Do **not** declare `RET04` superior or migrate it to Rust yet.

## D016 — First native Lean executable (`aleph-demand-check`) alongside Python & Rust

- **Decision:** Keep Rust (`src/alephir`) as the ingestion/SQLite/DAG engine, Python as the thin orchestration & experiment harness, and introduce a small pure-Lean-core executable (`omega_engine/alephir/lean/DemandCheck.lean` → `aleph-demand-check.exe`) for finite demand-preservation and transition-stability checking with proved soundness/completeness lemmas (`[propext]` max).
- **Rationale:** Establishes a verified Lean-to-native-executable path without attempting a premature full migration.

## D017 — Single-pass bottom-up `detect.py` normalization & C03 memory finding

- **Decision:** Keep `_normalized_subterms_fast` (single-pass `(norm, size)`) and cached head `type_key` lookups in `detect.py` (exact key/pair parity verified on C00/C01; `3.15×` faster / `4.32×` less RAM on C00).
- **C03 finding:** Full 802-shard Aleph ingest (`55,060` decls, `1.09M` unique nodes) succeeded in `129.25 s` but reached **`1.26 GB` Peak RSS** because `ExprInterner` retains every `NodeShape` in memory for the full run. Bounded LRU shape cache + `last_insert_rowid()` optimization is the top engineering target before `C04/C05`.

## D018 — Bounded per-declaration interner & `KEY_CACHE_LIMIT` in `src/alephir/src/store.rs` (O2)

- **Decision:** Replace the unbounded cross-declaration `ExprInterner` with a per-declaration `ExprInterner` + `local_row_cache`, plus a bounded `key_row_cache: HashMap<String, i64>` capped at `KEY_CACHE_LIMIT = 32_768`, and use `SqliteDb::last_insert_rowid()` when `db.changes() > 0` to skip redundant `SELECT` verification on newly inserted `expr_node` rows.
- **Evidence:** On C03 (`55,060` decls, `1,093,269` unique `expr_node`s, `6,830,123` visits), Peak RSS fell from **`1,262.66 MB` → `77.36 MB` (`16.32×`)** and wall time improved from **`129.25 s` → `115.31 s` (`1.12×`)** with exact count parity, byte-identical DB size (`600,715,264 B`), `PRAGMA quick_check = ok`, and `0` FK violations. Rust tests (`15/15`) and cross-language compat + crash-recovery tests (`8/8`) pass.

## D019 — Deduplicated retrieval metrics, Q08 false-friend reclassification, & `RET05_hybrid` (O1)

- **Finding:** Elaborated `type_tree` inspection of C02 showed zero true Lawvere diagonal fixed-point theorems (`Anomalon.Ground.DiagonalZero` and `Aleph.GeneratedCounting.cmFixedPoint` are false friends). Additionally, `retrieval_eval.py` previously allowed duplicate `decl_name` rows in top-10, inflating `r@10 > 1.0`.
- **Decision:** Reclassify `Q08` to `relevant_declarations: []` (`type-checked-no-match-in-C02-pending-human-signoff`), deduplicate `top()` and `_metrics()` by `decl_name`, and evaluate `RET05_hybrid` (`bm25 + 1.25 * mech_overlap`). All labels remain `pending-human-signoff` — never treated as independent human ground truth.

## D020 — Additive `decl_dep` / `decl_structural_sig` tables (`user_version=4`) & `coercion_stripped_key` dual slots

- **Decision:** Add `decl_dep` and `decl_structural_sig` additively inside `src/alephir/src/store.rs` while keeping `PRAGMA user_version = 4` (so existing schema-v4 readers remain compatible). Compute `peel_pi`, `conclusion_head`, `coercion_depth`, `stripped_type_key`, and `coercion_stripped_key` (with `collect_app_spine`, `remap_bvar` for dropped `BinderInfo = 3` binders, `is_coercion_leaf`, and dual-operator slots `op_bin`/`op_bin_inv`/`op_unary_inv`/`op_act`/`op_id`) in `src/alephir/src/expr.rs`, exposing `analyze-families` and `deps` CLI commands and thin wrappers in `engine_client.py`.
- **Evidence:** `cargo test --offline` `19/19`; `pi`-peeling raised non-null head coverage `3.52×` (`C01-proofs`), `4.17×` (`C03-clean`), and `81.25×` (`M01-Mathlib`); `coercion_stripped_key` clustered real `Group`/`AddGroup` duals on `M01-Mathlib` (`mul_inv_cancel_right` ↔ `add_neg_cancel_right`, `inv_mul_cancel_right` ↔ `neg_add_cancel_right`) with zero hardcoded names.
- **Constraint:** All family clusters carry `structural-lead-only-not-equivalence` and require Lean replay before any semantic equivalence claim.

## D021 — `.olean.private` shard merge & `--max-body-nodes` in `ExportIR.lean` (`0xC0000005` batch isolation)

- **Decision:** Merge sibling `.olean.private` shards in `omega_engine/alephir/lean/ExportIR.lean` when running on Lean `v4.36.0` module-split artifacts and bound proof-body extraction with `--max-body-nodes`. Quarantine malformed/truncated lines emitted by crashing batches instead of aborting the whole shard.
- **Evidence:** On `M01-Mathlib` (`v4.36.0`), `module_private_checked=true` on all `16,962` records, `12,750` `theorem` records, and `0` misclassified `axiom`s; on `C01-proofs` (`v4.33.0`, `--max-body-nodes 50000`), `737` theorem bodies extracted with `5/5` `inspect` round-trips.
- **Known defect recorded:** `3/6` `M01-Mathlib` batches hit Windows stack overflow `0xC0000005` (`rc=3221225477`), recovering `154/275` `.olean`s with `2` truncated lines dropped. Next Vertical A fix is making `tree`, `deps`, and `binders` iterative in `ExportIR.lean`.

## D022 — Flat `MinusOne`/`GenerativeReconstruction` placement, `PreMark.Read` boundary, & non-destructive B6 ledger

- **Decision:** Place new foundational and reconstruction Lean modules flat under `fm/lean/Aleph/` (`0.0.0.0.0.MinusAlephCore.lean`, `0.0.0.0.8.GenerativeReconstruction.lean`) with zero new subfolders and zero deletions of tracked files. Record the Section B6 elimination/absorption table and stale orphan `.olean` counts (`141` Aleph + `17` One) as a non-destructive audit ledger in `research/reconstruction_experiment_001.md`.
- **Boundary recorded:** `PreMark.Read` requires polymorphic host-type quantification `(X : Type) → (S → X) → X` which is not derived from bare `MinusOne.Confrontation` (`R02`); `0.0.0.0.0.MinusAlephCore.lean` uses `[propext]` on its `2` `bitConfrontation` bridge lemmas (`9/11` zero-axiom); `0.0.0.0.8.GenerativeReconstruction.lean` checks `20/20` constructions (`36/45` zero-axiom, `9/45` `[propext]`/`[Quot.sound]`, `0` `Classical.choice`).
- **Scope note:** No deletions of tracked `fm/lean/Aleph/` files or stale `.olean`s occur without explicit human authorization.

## D023 — Load split `.olean` / `.olean.server` / `.olean.private` shards via `Lean.readModuleDataParts`

- **Root cause confirmed (A02):** Calling `readModuleData` separately on `.olean` and `.olean.private` caused deterministic Windows access violation `0xC0000005` (`-1073741819`) on `Mathlib/Logic/Equiv/Multiset.olean` (68 KB) even when explicitly retaining both `CompactedRegion` handles, because `.olean.private` contains cross-region pointers.
- **Decision:** Switch `omega_engine/alephir/lean/ExportIR.lean:scan` to `Lean.readModuleDataParts` (verified identical signature on Lean `v4.33.0` and `v4.36.0`).
- **Evidence:** `M01-Mathlib-fixed` completed `272/272` modules (`16,199` decls, `0` failed batches, `0` dropped lines, `0` misclassified `axiom`s, `export_complete=true`, `12.03×` DAG sharing); `v4.33.0` `Obstruction` smoke test exited `0` (`58` decls).

## D024 — `0.0.0.0.8.GenerativeReconstruction.lean` is a benchmark, not a permanent foundational layer

- **Decision:** Keep `fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean` strictly as a bounded reconstruction benchmark (`20/20` constructions, `45` audited theorems). Do not build permanent Aleph dependencies on it; surviving constructions are to be placed at their earliest justified mathematical addresses or eliminated once external corpus convergence (`DV-03`–`DV-05`) matures.
- **Measurement discipline:** Always report `E_eliminated_structural_candidates` separately from `E_eliminated_lean_verified` (`0` until Lean replay certifies semantic equivalence) and count `template_bytes + param_bytes` in net byte ratios.

## D025 — Earliest-address migration of `PairQuotient` (`0.1.1.0.1`) & DV-03 replay scope

- **Decision:** Place the generic `CancellativeCommMonoid` `PairQuotient` construction (migrated from benchmark `0.0.0.0.8.GenerativeReconstruction.lean` `R14`/`R16`) at flat address `fm/lean/Aleph/0.1.1.0.1.PairQuotient.lean`, strictly earlier than both `0.1.1.2.0.SignedDifference.lean` and `0.1.1.3.0.RatioResidual.lean`, without deleting or breaking existing files.
- **DV-03 replay:** Replayed `5` real `Mathlib.Algebra.Group.*` clusters (`N=30`, `K=5`, `R=30`, `E_eliminated_lean_verified=25`, `0` axioms on all `16` audited symbols). Explicitly scoped as **one-law dual-notation + hierarchy re-export templates** parameterized by explicit operator and law hypotheses — not full elimination of `Group` theory.

## D026 — Multi-law derived proof replay separates theorem projection from genuine derivation

- **Evidence:** In `scratch/dv03_multilaw_replay.lean` (`v4.36.0`, `ML_EXIT=0`, `0` warnings, `0` axioms across all `16` audited symbols), `5` generic derived proofs (`op_inv_cancel_right_derived`, `inv_op_cancel_right_derived`, `op_inv_cancel_left_derived`, `inv_op_cancel_left_derived`, `op_inv_rev_derived`) derive all `10` real `Group`/`AddGroup` Mathlib theorems strictly from primitive axioms (`assoc`, `left_id`/`right_id`, `left_inv`), with `op_inv_rev_derived` compositionally reusing `inv_op_cancel_left_derived` and `op_inv_cancel_right_derived`.
- **Combined DV-03 Lean replay total:** `N = 40`, `K = 10`, `R = 40`, **`E_eliminated_lean_verified = 30`** (`C_R = 1.0`, `C_F = 4.0`), `0` axioms, `0` `sorry`.

## D027 — Rename `src/aleph/ir` → `src/alephir` (2026-12-25)

- **Decision:** The `aleph-ir` crate's canonical home is now `src/alephir`.
  The intermediate `src/aleph/` level is removed; no shim or forwarding
  directory remains at the old path. Crate name (`aleph-ir`), lib name
  (`aleph_ir`) and binary name (`aleph-ir`) are unchanged.
- **Rewiring:** `aleph_ir/engine_client.py` binary lookup and
  `src/alephir/tests/inventory_parity.py` (default `--bin`, repo-root
  `parents[3]`) point at the new path; living documents were mechanically
  path-updated in the same pass. Historical records (this file's earlier
  entries excepted by that mechanical update, the research merges in
  `docs/`, and `atlas/ANA-000-ALEPH/paper_change_log.md`) keep their
  as-was paths and are bannered or logged as historical.
- **Evidence:** `omega_engine/alephir/cleanup_ledger_2026_12_25.md`
  (census, rename ledger, verification receipts on the renamed tree).

## D028 — Sound layered normal forms, `coercion-stripped-v2`, retired name-prefix `basis_hint` (2026-12-30, Phase 07)

- **Decision:** Partly supersedes D020. `coercion_stripped_key` no longer
  collapses `proj` nodes or constants named `inst*`/`to[A-Z]*` into
  `tc_slot` (that merged `Prod.fst`/`Prod.snd`, `Int.toNat`/`List.toArray`);
  the key is hashed with the tag `coercion-stripped-v2`, so v1 keys in an
  existing database never coincide with v2 keys (re-ingest to recompute).
  `basis_hint` (constant-name prefix tiers) is replaced in the same column by
  a name-free bucket `structural:binders=<n>:head=<shape>`. Sound statement
  normal forms live in `src/alephir/src/domain/normalize.rs` (L2a: level
  algebra + universe relabelling; L2b: `syntactic-lead`), the transitive axiom
  census in `src/alephir/src/domain/axiom_census.rs`; CLI `aleph-ir
  normal-forms` and `aleph-ir axiom-census`.
- **Evidence:** `ALEPHIR_REFACTOR_007_RECEIPT.md`.

## D029 — `aleph-ir audit`: removals are certified only from one final environment (2026-12-30, Phase 08)

- **Decision:** `aleph-ir audit` (`src/alephir/src/application/audit_op.rs`,
  domain rules in `src/alephir/src/domain/audit.rs`) certifies a removal only
  when the corpus is the whole project, every dependency list is complete,
  the declaration has zero reverse dependents and zero elaboration attributes,
  and (for a duplicate) Lean promoted `@kept = @removed := rfl` under
  `{propext, Quot.sound, Classical.choice}`. Attributes and reverse
  dependents of every possible removal are re-read from one export of all
  modules in one environment with private and auxiliary declarations
  (`--pairs ... --include-internal --include-proofs`): the per-module export
  misses `attribute [simp] foo` in a later file and references from private
  declarations. Caller-supplied exports need `--whole-project` and
  `--single-environment`, which are caller statements.
- **Evidence:** `ALEPHIR_REFACTOR_008_RECEIPT.md`.
