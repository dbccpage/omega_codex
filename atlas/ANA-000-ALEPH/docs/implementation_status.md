# Implementation status — MUSE-IR-001 + MUSE-IR-002 remediation

## Final PR review repair — 2026-12-13

Structural identity now compares exported type/body trees and universe
counts, independently of the caller hint. Index schema v4 retains
different axiom audits as separate evidence and excludes superseded
rows from current queries or deduplication returns. Pre-v4 databases
are refused and must be recreated and re-ingested.

The review reproduced four regression failures before repairing them.
Validation uses Lean 4.35.0 and the full Python suite. Missing pilot
artifacts remain explicitly skipped, without a fresh strict-pilot claim.
See the final review entry in remediation_log.md for results and CI scope.

MUSE-IR-002 (PR #1273 review, REQUEST CHANGES): all P0/P1 findings
verified against code, then fixed — none refuted. Persistent DAG
identity (recursive content keys, immutable), verification edge
contracts (kernel-checked-statement ≠ promoted edge), inventory
resume key + two-pass closure, index schema v2 environment-qualified
identities + stale propagation, env digest relabelled partial replay
fingerprint (provenance-binding prohibited), shared versioned schemas
+ end-to-end integration test, strict raw-byte regression with pinned
manifest. Suite: 133 tests OK; strict regression 27/27. Detail:
remediation_log.md. CI failures appear unrelated (missing TS/Rust
paths) but base equivalence unestablished — not claimed.

AuthorityEffect: None. Lean 4.35.0 throughout (toolchain-upgraded vs
Astra's 4.33.0 pilot; 4.33.0 not used). Python 3.12 stdlib only.

## Pilot reproduction (39 files)

Sources fetched from dbccpage/omega_codex; 38/39 Git blobs match pin
`0b2f2e20…`. One drift: `Aleph/1.1.0.0.198.FiniteDistinction.lean`
(`c634a095…`→`8557dd3d…`), fetched bytes used and labelled.
39/39 files compile under 4.35.0 (72 deprecation warnings, 0 errors).

| Measurement | Astra (4.33.0) | Reproduced (4.35.0) |
|---|---:|---:|
| Records | 2,415 | 2,414 |
| Aleph def / theorem | 893 / 1,096 | 888 / 1,100 |
| Math def / theorem | 194 / 232 | 194 / 232 |
| Candidate pairs | 29 | 29, byte-identical `results.tsv` |
| Same-body rfl / diff-body rfl / iff / separated / unresolved | 5/7/1/1/15 | 5/7/1/1/15, byte-identical `adjudicated.tsv` |
| Law hits | 42 (18/15/7/1/1) | 42, byte-identical `laws.tsv` |
| rfl axiom-free | 12/12 | 12/12, byte-identical `checked.log` |
| Bridge probes | — | byte-identical `bridge.log` |

Discrepancies, investigated:
- +4 theorems: fully identified as source drift — 4 additive `Wd2.*`
  theorems in FiniteDistinction; proven by compiling/exporting pinned
  bytes alone (name diff = exactly those 4).
- −5 defs: toolchain effect (4.33→4.35 generated-helper
  emission/visibility), not decl-identified; drift contributes 0 defs,
  38/39 sources byte-pinned, Astra's decl.jsonl not supplied. No effect
  on pairs or laws.
- `verify.py` not run as-is (no `evidence/` tree supplied; hard-asserts
  Astra counts) — replaced by byte diffs + `tests/run_regression.py`
  (19 PASS / 0 FAIL / 0 SKIP with baseline present).

## Slices completed

| Slice | Files | Tests |
|---|---|---:|
| Inventory + IR + index | `lean/ExportIR.lean`, `aleph_ir/{ir,inventory,index}.py` | 13 |
| Detection + laws | `aleph_ir/detect.py` (~1,490 lines) | 34 |
| Verification + obstruction + refinement | `aleph_ir/{verify,obstruction,refine}.py` | 26 |
| Evaluation + adversarial | `aleph_ir/evaluate.py`, 9 fixtures | 15 |
| **Total** | | **88 OK, exit 0 (12.5 s)** |

Integration measurements on the reproduced pilot (coordinator-run):
- `ExportIR.lean` over 39 pilot `.olean`s: exit 0, 2.6 s, 2,569 records
  (theorem 1,332, def 1,082, ctor 75, recursor 40, inductive 40) —
  superset of pilot visibility filter, kinds beyond def/theorem included.
- Index ingest: 2,569/2,569 inserted, 6.4 s, DB 17 MB.
- Detector `--mode cross` on pilot decl.jsonl: 41.5 s, **29 candidate
  pairs (exact pilot match)**, 124 law hits. All 42 pilot hits recovered
  (0 missing); extras are the two extensions beyond pilot shapes:
  reconstruction `d (N x) = q x` (+63 over round-trip 15) and
  certificate_validation (+19, no pilot role). 110 joined profiles,
  3,151 subterm pairs, `incomplete=false`.

## Evaluation (pilot, ground truth = adjudicated.tsv)

| method | cand/query | hits@10 | missed | false prom. | unresolved |
|---|---:|---:|---:|---:|---:|
| name-search | 8.286 | 12 | 1 | 2 | 13 |
| normalized-tree | 0.333 | 5 | 8 | 0 | 15 |
| typed-law | 0.190 | 1 | 12 | 1 | 14 |
| lean-replay | 1.381 | 13 | 0 | 0 | 12 |

Body-tree matching finds only the 5 same-body bridges (pilot's 7-of-12
effect); name search false-promotes; replay promotes nothing from
4.33.0-stamped records against a 4.35.0 check (12 flagged
`toolchain_mismatch_not_promoted`). Synthetic-corpus table in slice report.

## LLR baseline

At the historical IR pilot, `experiments/anomalon/aleph_llr/` had already moved to `fm/aleph_llr/`. The current consolidated location is `omega_engine/alephir/llr/` (README, CODEX_FOLLOWUP, five Python harness files, evidence/).
Functionality owners mapped: canonical normalization
(`normalizeColumn`, `structural_iff_decode_normalize`), reconstruction
(`decode`, `boundLLRCheck_reconstructs`), occurrence selection (untyped
`selectOccs`/`restrict*`; typed `OccurrenceSelection` in
`0.8.1.0.6` file not in the 39 — README headline only), append
(`combine*`, `0.8.1.0.7`), composition (`selectOccs_flatten`,
`restrict_flatten`, `incremental_is_batch`), source binding
(`BoundLLR`/`boundLLRCheck*` + receipt hashes). The pilot did not modify LLR. The consolidation of #1283 and #1284 moves the 19 files from
`fm/aleph_llr/` at `cc4b1c4f` into `llr/`. It adds package imports and
`aleph_ir.llr.reference_sweep()`, resolves audit paths against the checkout,
and updates live campaign paths. Historical evidence retains the original
bytes. The reference sweep covers 7,381 row inputs. The integration tests
compare the induced partitions of positions on 121 columns and exercise an append
obstruction. These checks give finite Python evidence only. No Lean
declaration or verification rule changed.

## Failed attempts / limits

- Detector in-bucket pair scoring is quadratic (emission bounded only);
  41.5 s on 2,414 records is dominated by subterm/law passes — profile
  before corpus scale.
- Parameter signatures compare raw de Bruijn indices: conservative join
  refusal, no false merges, some true joins refused.
- `exact-structural` compares freshly exported normalized declarations.
  Caller-supplied verify statements are replayed and checked against
  elaborated contracts; semantic adequacy stays with the owner.
- ExportIR `quot` branch compiles, unexercised. Closure digest resolves
  the complete discovered source tree (`?` for imports outside it).
- Finite-search obstruction claims bounded to their enumeration.

## Unresolved obligations / next executable slice

1. **Corpus inventory dry run**: run inventory over a bounded shard of
   `fm/lean/Aleph` (e.g. 500 files) with batch/resume, measure time and
   status distribution; then extraction from trusted matching artifacts
   only. Missing artifact stays unverified.
2. Detector performance: index rare-subterm scoring to remove quadratic
   in-bucket cost before any >10k-record run.
3. Law-hit adjudication sample: manually verify a sample of the +63
   reconstruction and +19 certificate leads against complete contracts;
   measure lead precision before trusting joined profiles.
4. Hold-out evaluation per spec §4: whole import families held out,
   known-bridge recall; production gate = replayable proof per promoted
   positive edge, replayable separating instance per promoted negative.
5. Typed occurrence-selection owner (`0.8.1.0.6`) fetch + LLR interface
   test against detector profiles.

## MUSE-IR-003 status
Second-review remediation complete in staging: elaborated contract
validation, inventory deletion/batch invalidation, schema-v3 evidence
identity + lifecycle enforcement, evidence levels/recorded-evidence,
adversarial pack tests (test_ir003_*.py), PR #1274 corpus evaluation
(pr1274_evaluation.md). Fences: vacuity exact False/Empty only;
partial fingerprint never environment-compatible; pre-v4 DBs refused;
staged FiberDescent import fenced (extracted decls used); CI base
equivalence unestablished.

## Aleph IR V0 Pipeline Update (2026-12-19, base `9d7f1dc59d`, Lean `4.33.0`, Rust `1.99.0`, Python `3.12.10`)

- **Native Lean executable component (`CHECKED`):** Added `omega_engine/alephir/lean/{lean-toolchain,lakefile.toml,DemandCheck.lean}` and compiled native `aleph-demand-check.exe` (`4/4` jobs, `4.5s`, pure Lean `4.33.0` core + `Lean.Data.Json`, zero Mathlib, zero `sorry`). Proved `checkPairForDemand_none_iff` (`[propext]`), `checkPairForDemand_some_sound` (`[propext]`), `jointReport_preserves_report` (no axioms), and `jointReport_preserves_demand` (no axioms). Verified differentially against Python `obstruction.py` across 6 finite cases + 3 malformed/out-of-bounds refusals.
- **Canonical Lean consolidation (`CHECKED`):** Consolidated `FiniteLiftObstruction` into [`fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean`](../../../fm/lean/Aleph/0.8.1.0.10.FiniteLiftObstruction.lean) (exit `0`, `[propext, Quot.sound]` only; compatibility copy retained in `lean/FiniteLiftObstruction.lean`).
- **Detector performance optimization (`CHECKED`):** Replaced quadratic `_normalized_subterms` re-traversal in `aleph_ir/detect.py` with single-pass bottom-up `_normalized_subterms_fast` + cached head `type_key` lookups + optional `max_pair_budget`. On C00 (`58` decls): `subterm_index` **`2,189.9 → 694.9 ms` (`3.15×` faster)**, peak RAM **`6.31 → 1.46 MB` (`4.32×` lower)**, `subterm_candidate_pairs` **`388.1 → 71.8 ms` (`5.41×` faster)** with exact key/pair parity (`1,237` keys, `54` pairs). On C01 (`660` decls): `5.06 s` / `11.05 MB` / `9,907` keys / `946` pairs / `13` law hits. `test_detect` + `test_aleph_ir_005`: **`79/79 OK`**.
- **Typed LLR, operational Omega compression, & PG/DAG staging (`CHECKED`):**
  - Extended `aleph_ir/llr.py` with `CANONICAL_LEAN_OWNERS` (`0.8.1.0.{0..8}`), typed `OccurrenceSelection` (`select`, `compose`, `restrict_normalized`, bounds/bool refusal), and `check_append_obstruction`.
  - Added `aleph_ir/omega_compress.py` (`compress_under_demand` → `ACCEPTED | REPAIRED_WITH_RESIDUAL | REFUSED | UNRESOLVED`, reusing `obstruction.py`, `refine.py`, and optional native Lean cross-check).
  - Added read-only `aleph_ir/pg_dag_bridge.py` projecting SQLite records to zero-NULL `omega_codex` staging dicts (`vector_similarity_is_lead_only=True`; live PostgreSQL untouched).
- **Full Aleph inventory & incremental revalidation (`CHECKED`):** Scanned `fm/lean/Aleph` (`1,106` `.lean` + `46` non-Lean = `1,152` discovered, `802` `.olean` total, `661` stem-matched, `1,253` resolved import edges, `0` ambiguous, `1,021` external/unresolved, `613` complete closure certificates) in `12.4 s` (`1.86 MB` DB, `5` batched passes). Incremental test on 20 linked files: modifying `Base.lean` invalidated exactly `10` (`Base` + `Child1..9`) and skipped `10` untouched (`Indep10..19`).
- **C03 full precompiled Aleph export & Rust ingest (`CHECKED`):** Exported **`802/802`** `.olean` shards in `9` batches (`206.2 s`, `0` failed, `0` truncations, `47` zero-emitted, `compiler_identity=4.33.0`, proof bodies omitted) → **`55,060` declarations**, `167,989,385` bytes. Rust `aleph-ir.exe ingest --batch-size 100`: **`129.25 s`** (`426.0 decls/s`, `52,844.1 expr_visits/s`), **`1,093,269` unique DAG nodes / `6,830,123` visits (`6.25×` sharing)**, `PeakWorkingSetSize = 1,262.66 MB`, DB **`600,715,264` B**, query latency **`20.52 ms`**, `PRAGMA quick_check = ok`, `0` FK violations.
- **Law adjudication & held-out family eval (`CHECKED`):** On C01's `13` law hits: `10/13` (`76.9%`) represent genuine mathematical laws/invariants (e.g., `obstructionIn` iff, `profile_kernel_iff_futureEq`, `joint_eq_iff`, `ofNat_ctorIdx`), `3/13` are compiler/unfolding/commutation leads (`Fin.castLE.eq_1`, `endorsement_run_updates_commute`, `Unpointed.KeepEndorsement.joint.eq_1`). Held-out import family split (`190` train vs `333` held-out): `0` exact same-type cross pairs, `verified_pairs=0`, `false_promotions=0`. All `8` adversarial cases in `tests/test_aleph_ir_v0.py` pass (`6/6` tests OK).

## O2 / O1 / O4 Update (2026-12-19, base `5d71f11968`)

- **O2 (`store.rs` bounded cache, `CHECKED`):** Per-declaration `ExprInterner` + `KEY_CACHE_LIMIT = 32_768` + `last_insert_rowid()` fast path reduced C03 (`55,060` decls, `1,093,269` unique nodes) Peak RSS **`1,262.66 → 77.36 MB` (`16.32×` lower)** and ingest time **`129.25 → 115.31 s` (`1.12×` faster)** with exact parity, `quick_check = ok`, `0` FK errors. Rust unit tests `15/15 OK`; Python/Rust parity + compat + crash-recovery tests `8/8 OK`.
- **O1 (Type-level adjudication + `RET05_hybrid`, `CHECKED` pending human sign-off):** Reclassified `Q08` (`lawvere_diagonal_obstruction`) to `relevant_declarations: []` after checking elaborated `type_tree` constants (`DiagonalZero` and `cmFixedPoint` are unrelated false friends). Fixed duplicate-name inflation in `retrieval_eval.py:top()` / `_metrics()`. Deduplicated C02 results (`9` scored queries): `RET05_hybrid` leads `P@10` (`0.1667`) and `R@10` (`0.5556`); `RET01_lexical_bm25` leads `MRR` (`0.6389`); `RET04_mechanism` leads `Hits@10` (`0.8889`, `8/9`) and `misleading@10` (`0.0000`).
- **O4 (`fm/lean/Math/Algebra` read-only inventory, `CHECKED`):** Scanned `2,135` `.lean` files (`4.34.1`) in `4.82 s` (`442.6 files/s`, `3.98 MB` DB, `4,383` resolved import edges, `1,213` external/unresolved, `0` ambiguous/duplicate, `8` complete closures). No Math files modified or compiled.

## Dual-Vertical Execution Summary (2026-12-19, base `507f8c641d`)

Full experimental report: `reconstruction_experiment_001.md` (historical path, retired/not in current tree).

- **Engine & exporter (`CHECKED`):** `lean/ExportIR.lean` merges `.olean.private` shards on Lean `v4.36.0` and supports `--max-body-nodes`. `src/alephir/src/expr.rs` adds `peel_pi`, `conclusion_head`, `coercion_depth`, `stripped_type_key`, and `coercion_stripped_key` (with `collect_app_spine`, `remap_bvar`, `is_coercion_leaf`, and dual-operator slots). `src/alephir/src/store.rs` adds `decl_dep` and `decl_structural_sig` tables (keeping `PRAGMA user_version = 4`), `analyze_families`, and `query_deps`, exposed via CLI (`analyze-families`, `deps`) and `aleph_ir/engine_client.py`. `cargo test --offline` → `19/19`; `test_rust_engine_parity` + `test_store_compat_and_recovery` → `8/8`; `test_dual_vertical_v1` → `3/3`.
- **Vertical A bounded corpora (`CHECKED`):**
  - `C01-proofs` (`v4.33.0`, `--include-proofs --max-body-nodes 50000`): `23` modules, `2,152` decls (`737` theorem bodies, `1,845/1,845` def+thm), `24,397` dep edges, `85,500` unique / `509,248` visits (`5.96×`), `25.28 MB` Peak RSS, `7,985.78 ms`, `qc=ok`, `0` FK errors, `5/5` `inspect` round-trips.
  - `M01-Mathlib` (`v4.36.0`): `154/275` receipts emitted (`3` batches hit Lean `0xC0000005`, `2` truncated lines dropped), `16,962` decls (`12,750` `theorem`, `0` misclassified `axiom`s, `module_private_checked=true`), `206,702` dep edges, `498,860` unique / `4,388,634` visits (`8.80×`), `54.85 MB` Peak RSS, `114,202.65 ms`, `old_head=189 → conclusion_head=15,356` (`81.25×`), `max_coercion_depth=13`.
  - `C03-clean` (`v4.33.0`, `141` Aleph + `17` One stale orphan `.olean`s excluded, proof bodies omitted): `698` live `.olean`s, `63,619` decls, `597,437` dep edges, `1,291,215` unique / `7,547,614` visits (`5.85×`), `77.91 MB` Peak RSS, `254,875.85 ms`, `814,911,488 B` DB, `qc=ok`, `0` FK errors, `old_head=9,642 → conclusion_head=40,190` (`4.17×`).
  - `I04-Math-10k` (`v4.34.1`, read-only source inventory): `11,582` `.lean` files across `8` roots, `25,188` resolved / `8,397` unresolved (`8,362` external, `35` missing), `0` ambiguous / `0` duplicate module identities, `121` complete closures, `49,841.89 ms` (`232.4 files/s`).
- **Vertical B flat Lean modules (`PROVED`, bounded models):** `fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean` (`9/11` zero-axiom, `2/11` `[propext]`), `0.0.0.0.0.PreMark.lean` (`4/4` zero-axiom), and `0.0.0.0.8.GenerativeReconstruction.lean` (`R01`–`R20`, `36/45` zero-axiom, `9/45` `[propext]`/`[Quot.sound]`, `0` `sorry`, `0` `Classical.choice`, `0` custom axioms).
- **Zero destructive deletions:** No tracked files under `fm/lean/Aleph/`, `fm/lean/Math/`, or `ANA-000-ALEPH/` were modified or deleted; live PostgreSQL was not touched.

## PR #1559 Review Repairs (2026-12-19)

- **A01/A02 (`CHECKED`):** Fixed `0xC0000005` cross-region compacted-pointer access violation in `lean/ExportIR.lean` by switching to `Lean.readModuleDataParts`. `M01-Mathlib-fixed` completed `272/272` modules (`16,199` decls, `0` failed batches, `0` dropped lines, `0` misclassified `axiom`s, `export_complete=true`, `77.38 MB` Rust RSS).
- **A03–A07 (`CHECKED`):** Added explicit `completeness` block & per-process RSS fields in `corpus_pipeline.py`; added idempotent `backfill_deps_and_sigs` (`A04`) and `node_statuses`/`status_counts` (`A05`) in `src/alephir/src/store.rs`; added adversarial capture/collision/under-application/`mdata` tests (`A06`) in `src/alephir/src/expr.rs`. `cargo test --offline` `24/24 OK`; Python suite `11/11 OK`.
- **DV-03 (`CHECKED`, structural only):** Mechanical anti-unification on `4,026` `Mathlib.Algebra.Group.*` theorems yielded `K=340`, `R=742` (`0` round-trip failures), `C_R=0.1843`, `C_F=2.1824`, `1.911×` net byte ratio (counting `template + params`), `E_eliminated_lean_verified=0`.
- **Benchmark classification:** `fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean` is retained as a benchmark artifact only, not a permanent foundational layer.

## PR 1581 worker follow-up

Base a2752f87bfc1dbec3a0f5c3dba8a2cc61a15292e includes PR 1575. The [operator guide](declaration_audit.md#offline-worker) covers the two durable stages. The experiment (`../research/reconstruction_experiment_001.md#autonomous-replay-controls`, historical path, not in current tree) records the external replay terms. Use separate databases for Lean versions.

CHECKED at 3e7c57335865d1b72deafb99655f7fe282b598b3 with Lean 4.33.0 on the eleven Aleph 0.0.0 modules plus 0.2.1.0.0.Collision. All twelve completed indexing and replay. There were 898 declarations, 287 theorem bodies, 2,429 condition identities, five checked axiom-free identity transports, 37 checked reconstructions and 251 residual theorems. The unchanged restart ran no jobs in 0.235 s. This sample predates the Lean 4.35 migration on main.

The earlier 154/275 and subsequent 272/272 Mathlib runs lack comparable input manifests. Neither the three-module difference nor the exporter crash cause is resolved. Full semantic coverage, general binder rewriting, full tactic and instance histories, Windows verification and 1/8/24-hour soaks are PENDING.
