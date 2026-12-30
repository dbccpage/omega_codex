# ALEPHIR_REFACTOR_002 — Phase 02/10 receipt: faithful native extraction

AuthorityEffect: None.

| Item | Value |
|---|---|
| Review | `ALEPHIR_ADVERSARIAL_REVIEW_001.md`, TARGET 002 |
| Phase 01 | PR #1827 head `9122556258bdf4f1be620129fd3c7183b99c052c` confirmed, merged as `8d9edde4d3af9e88febbc6dd84afb68823246a5a` (merge commit; the repository refuses squash) |
| Start commit | `8d9edde4d3af9e88febbc6dd84afb68823246a5a` (`origin/main` after the merge) |
| Implementation commit | the first commit on this branch (SHA in the PR; this receipt is in the same commit) |
| Branch | `claude/alephir-refactor-02-native-extraction` |
| Toolchain | Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Lake 5.0.0-src+eb6cafb, rustc/cargo 1.100.1, Python 3.13.18, Linux x86_64 |
| Exporter | `fm/lean/AlephIR/ExportIR.lean` sha256 `0508c1d5…0802`; built `aleph-export-ir` sha256 `8a762443…16f4` (118.9 MB, this machine) |
| Inventory input | PR #1823 (merged 2026-12-29), `fm/lean/Aleph/_aleph_tree.json`, read as a historical snapshot |

Labels: **PROVED** (Lean kernel / mechanised), **CHECKED** (a command run here, result quoted), **REPORTED** (stated from reading code, not executed), **ASSUMED**, **REFUTED**, **OPEN**.

## Files modified

- `fm/lean/AlephIR/ExportIR.lean` — rewritten (one source; compiled and interpreted forms). `export-ir-v2` records, environment and scan modes, census, attributes, SHA-256 provenance (pure-Lean SHA-256 with FIPS `#guard` vectors), iterative traversals, receipts v2.
- `fm/lean/lakefile.toml` — `[[lean_exe]] aleph-export-ir` (root `AlephIR.ExportIR`).
- New Python: `aleph_ir/domain/export_ir_v2.py` (record authority checks), `aleph_ir/domain/export_paths.py` (Windows/POSIX path rules), `aleph_ir/infrastructure/export_ir_exe.py` (locate exporter, recompute digests).
- Consumers: `domain/ir.py` (`DeclRecord.export_v2`, schema check, stub → `unresolved`), `domain/schemas.py`, `domain/detect_records.py`, `domain/export_receipt.py` (v2), `infrastructure/corpus_export.py`, `expr_dag.py`, `production_archive.py`, `production_discovery.py`, `production_run.py`, `verify_replay.py`, `entrypoints/wdp_reasoning.py`.
- Rust: `src/alephir/src/application/corpus_ops.rs` (refuse `schema_version > 2` and unknown `kind_status`; public stub stored as kind `unresolved`) + one test.
- Docs: `omega_engine/alephir/docs/EXPORT_IR_V2.md` (contract).
- Tests: new `tests/test_export_ir_v2_phase02.py` (27), `tests/test_export_paths_phase02.py` (10), fixtures `tests/fixtures/export_ir_v2/ExpV2{Base,Mid,Top,Attrs,Module,Deep}.lean`; updated `test_export_receipt_contract.py`, `test_aleph_ir_005.py`, `test_expr_dag.py`, `test_wdp_reasoning_e2e.py` (v2 receipt, SHA-256), `test_evaluate_adversarial.py`, `test_schemas_e2e.py` (path repair, see D9).
- Tools: `omega_engine/alephir/experiments/export_ir_bench/{bench.py,corpus_run.py}`.

## Defects, reproductions, repairs

| # | Original defect | Reproduction (before) | Repair | Status |
|---|---|---|---|---|
| D1 | No executable; every export ran `lean --run` | v1 interpreted on Mark: 1.20–1.27 s, 1.64 GB RSS (CHECKED) | `[[lean_exe]] aleph-export-ir`; all production callers use it | CHECKED |
| D2 | Module-system theorems/defs read from the public `.olean` as `axiom` | v1 on `ExpV2Module` without `.olean.private`: `pubThm`, `pubDef`, `usesPriv` → `"axiom"` (CHECKED) | Environment mode loads the private view (`OLeanLevel.private`, `setExporting false`). Scan mode without the private shard emits `kind_status: public-stub-unresolved`, `body_status: unavailable`; consumers read kind `unresolved`, never `axiom` | CHECKED |
| D3 | No axiom census in export | v1 records carry none | `axiom_census` per record via `Lean.collectAxioms` (environment mode), with direct syntactic, direct axiom, transitive, missing-constant fields and status | CHECKED |
| D4 | FNV-1a-64 over the base `.olean` only | v1 receipt `artifact_digest_alg: fnv-1a-64` | SHA-256 over `.olean`, `.olean.server`, `.olean.private` of each requested module (all loaded shards with `--hash-all-loaded`); `artifact_digest_alg: sha256`; consumers recompute | CHECKED |
| D5 | Missing metadata: reducibility hints, ctor/rec `is_unsafe`, mutual `all`, recursor rule `rhs` deps, value deps when proofs omitted, imports | v1 record fields | v2 fields `reducibility_hints`, `is_unsafe`, `safety`, `mutual_group`, `deps_value(+status)`, `deps_rules`, `deps_direct`, `extra.rules[].rhs/rhs_deps`, receipt `module_imports` | CHECKED |
| D6 | No attributes | — | `attributes` with `queried`/`not-queried` status: simp (all simp sets, priority, post, rfl, unfold forms), instance (priority, kind), coe, coe_decl, ext, reducibility; entries kept as recorded | CHECKED |
| D7 | Recursive traversals (`Expr`, `Level`, `Name`) | — | explicit work stacks everywhere; depth-2000 application, 1600 binders, 1600 lets extracted | CHECKED |
| D8 | `CompactedRegion` never freed; scan mode segfault after freeing while still referenced (found during this work, rc 139) | rc 139 on scan of Mark after a naive free | `scanLoaded` (noinline) consumes module data, flush stdout, then `CompactedRegion.free`; environment mode flushes then `freeRegions` | CHECKED (rc 0 on all runs) |
| D9 | 11 tests skipped: `REPO_ROOT = ROOT.parent` was `omega_engine/`, so `fm/lean/AlephIR/ExportIR.lean` and the Lean fixtures were never found | `test_evaluate_adversarial` 10 skips, `test_schemas_e2e` 1 skip | `ROOT.parent.parent`; the newly running `test_end_to_end` also needed `load_records(lines)` (API changed earlier); expectation `schema_version == 2` | CHECKED: 18 → 7 skips; `test_all_fixtures_compile` (on the baseline failure list) now passes |
| D10 | `envQuery` without `setExporting false` | REPORTED (v1 source) | environment view set non-exporting in both modes | REPORTED |
| D11 | Unknown flags and bad `--max` silently ignored | REPORTED | `parse` returns `Except`; unknown flag or non-numeric `--max` → exit 2 with a message | CHECKED |
| D12 | `.olean` given for a module could differ from the one Lean loads | — | refused: `failed-module-path-mismatch` | CHECKED (test) |

## Schema changes

Record `export-ir-v2` (`schema_version: 2`), receipt `aleph_ir.export_receipt/v2`; full field list, missing-information semantics and compatibility in `omega_engine/alephir/docs/EXPORT_IR_V2.md`. v1 field names and meanings are unchanged. Parity (CHECKED): native v2 vs v1 interpreted on Mark, 132 = 132 names, 0 mismatches on `kind`, `level_params`, `type_tree`, `body_tree`, `type_binders`, `body_binders`, `deps_type`, `deps_body`.

## Extraction fidelity

| Declaration kind / feature | Extracted | Notes |
|---|---|---|
| axiom | yes, `body_status: not-applicable` | custom, shadowed (`Fake.propext`), real |
| theorem | yes; body with `--include-proofs`, else `omitted-policy` with `deps_value` kept | private theorems: kind `theorem` (CHECKED) |
| def, abbrev, opaque | yes; hints, safety | `opaque` value extracted |
| inductive, ctor, recursor | yes; params, indices, nested, reflexive, unsafe; recursor rules with `rhs`, binders, deps | |
| quot | yes, `quot_kind` | |
| mutual blocks | `mutual_group` for defs, theorems, inductives, recursors | `isEven/isOdd`, `Even/Odd` (CHECKED) |
| universe params | names in order, `["u", i]` in trees | |
| binder info, `let` nonDep | inline in trees, names in `*_binders` | all three binder kinds seen at depth 1600 |
| `Expr.mdata` | erased, counted in `tree_stats.mdata_erased` | (CHECKED 1 on `withMData`) |
| `fvar`/`mvar` | counted, never hidden | none occur in kernel constants |
| module provenance | `module`, `source_file`, `module_imports`, loaded modules | |
| public stub without private shard | `public-stub-unresolved` | never `axiom` to consumers |

## Census negative controls (environment mode, CHECKED by `test_census_negative_controls`)

| Declaration | transitive_axioms |
|---|---|
| `constructive`, `constructiveDef` | `[]` |
| `classical` | `Classical.choice, Quot.sound, propext` |
| `withSorry` | `sorryAx` |
| `nativeDec` (`decide +native`) | `ExpV2Top.nativeDec._native.decide.ax_1_1` |
| `hidden3` (custom axiom behind 3 declarations in 3 modules) | `ExpV2Base.customAx` (direct_axiom_deps `[]`) |
| `shadowed` | `Fake.Classical.choice, Fake.propext` (not the standard names) |

`verify_replay` keeps the Phase 01 `#print axioms` + `AxiomCensus.lean` agreement check unchanged and adds a third check: the export record's collected census must equal it, else `RuntimeError` and nothing is recorded (`_corroborate_export_census`). The Phase 01 policy tests pass through the native env-query path (CHECKED, `test_verify_axiom_policy_phase01`, 10 OK).

## Benchmarks (Mark = `Aleph.«0.0.0.0.1.Mark»`, 132 records, this cloud box)

| Run | wall (s) min / median / max | peak RSS | stdout |
|---|---|---|---|
| v1 interpreted, `--include-proofs`, scan (baseline) | 1.200 / 1.247 / 1.274 (3 runs) | 1,635,644 KiB | 441,971 B |
| v2 interpreted, env mode, proofs | 3.758 / 3.870 / 3.920 (3) | 2,081,364 KiB | 694,821 B |
| v2 native, env mode, proofs | 0.238 / 0.245 / 0.324 (7) | 437,832 KiB | 694,821 B |
| v2 native, env mode, no proofs | 0.233 / 0.238 / 0.324 (7) | 438,052 KiB | 541,042 B |
| v2 native, scan mode, proofs | 0.062 / 0.062 / 0.063 (5) | 73,524 KiB | 631,917 B |
| v2 native, cold (after `drop_caches`) / next warm run | 0.953 / 0.265 | | |

Native phase split (`--timings`, 3 runs): import 103–111 ms, extract 15–16 ms, serialize 8–9 ms, SHA-256 provenance 31–32 ms. Process start (no import) 33 ms. `--hash-all-loaded` (1,962 shards): provenance 8.07 s (pure-Lean SHA-256 ≈ 10 MB/s).

Result against the <0.5 s target: met warm (0.24–0.32 s); not met cold (0.95 s). The review's "12–29 s per batch" baseline was not reproduced here: the v1 interpreted run on Mark took 1.2 s on this machine (REFUTED as a figure for this machine; may hold on the laptop). v2 interpreted is 3× slower than v1 interpreted because it imports the environment; it is a parity path only.

## Corpus validation (CHECKED, `experiments/export_ir_bench/corpus_run.py`, `--include-proofs --env-or-scan`, batches of 25)

Inventory refreshed from disk (PR #1823 snapshot in brackets): `fm/lean/Aleph` holds 3,398 files [3,395], 3,382 `.lean`, 818 numeric-enumerated [818], 2,564 unenumerated [2,563]; per subtree `SciencesTFQMPaper` 1,789, root 845, `WitnessedDifference` 297, `Sciences` 164, `AlephExternal` 99, `Sciences2` 97, `Discovery` 50, `Core` 40.

Built for the run: `lake build CosmosCheckpoint SpineReplays GenesisCoreFoundations GenesisFoundations GenesisPrototype ContactChecks LegacyGenesisImports CheckpointMath AlephSrcMath` — exit 1; failures already on main: missing source files `WeightedFlipChannel`, `Aleph.Sciences.Relativity.HappyMincut`, `…PatchInterval`, `Aleph.Sciences.Quantum.AmplitudeBridge` and their dependents (`1.2.0.0.57.DiagonalErasure`, `1.2.0.0.72.Checkpoint`, `LinearAlgebra.SquareGramRepair`, `WitnessedDifference.ClassicalCorner`, `1.1.0.0.161.ShadowPhaseBlindDescent`).

Exported every built project module: 201 modules (131 `Aleph` incl. numbered core, 29 `WitnessedDifference` (unenumerated Aleph), 12 `Computation`, 3 `Algebra`, 3 `Reasoning`, 2 `PhaseKernels`, 7 `AlephIR`, others), 16,338 records, 759 MB with proofs, 164 s wall. Outcomes: 201 `emitted`, 201 environment mode, 0 failures, 0 schema problems, 0 provenance mismatches. Kinds: theorem 7,547, def 7,271, ctor 744, inductive 385, recursor 385, opaque 6; `kind_status` all `extracted`; census `collected` 16,338/16,338; non-empty simp 864, instance 280; max tree depth 434. Failures by kind and reason: none.

Not covered (OPEN): external math (`fm/lean/External`, Mathlib-based; this lakefile has no `require`, so it cannot be built here), the 4.33 / 4.36 corpora of `corpus_oleans.py` (foreign toolchain, see below), unbuilt Aleph modules (the build failures above, and libraries not in the target list).

## Tests

| Command (from `omega_engine/alephir` unless noted) | Result |
|---|---|
| `python3 -m unittest tests.test_export_ir_v2_phase02 tests.test_export_paths_phase02` | 37 OK |
| `python3 -m unittest discover -s tests -t .` | 714 run; 8 errors/failures, all on the Phase 01 baseline list (`test_digests_match_raw_files`, `test_dv_r08_…`, `test_toolchain_mismatch_flagged_not_promoted` (fixture file never committed), `test_astra_documents_and_baseline`, `test_second_wave_…`, `test_six_assignments_…`, import errors `test_rust_engine_parity`, `test_store_compat_and_recovery`); 7 skipped (was 18); no new regression |
| Phase 01 modules (`test_reconstruct_audit_phase01 … test_ir003_index`) | 128 run, OK once `src/alephir` is built (`test_pg_dag_staging_bridge_zero_nulls` needs the Rust binary: environmental) |
| `cargo test --release` in `src/alephir` | 63 passed (62 + 1 new) |
| `lake build AlephIR aleph-demand-check aleph-export-ir` in `fm/lean` | success |
| WDP end-to-end (`test_wdp_reasoning_e2e`, builds and runs the native exporter) | OK |

## Paths (CHECKED at string level only)

`export_paths.py` and the Lean `normSep`/`libRootOf` treat `\` and `/` alike, keep UNC `//`, compare drive letters case-insensitively and module names case-sensitively; spaces, nested modules, `«»`-quoted components, missing artifacts and executable discovery (`.exe` on `nt`, `ALEPH_EXPORT_IR_BIN` must exist, no silent fallback) are tested. Nothing here ran on Windows: live Windows execution is OPEN.

## Remaining trust assumptions

- ASSUMED: the Lean 4.35.0 kernel, `importModules`, `collectAxioms` and `.olean` reader are correct; extraction reads what they return.
- `environment_authenticated: false` by default: only the requested modules' shards are hashed; imported modules are identified by name and search path, not by digest (`--hash-all-loaded` hashes all 1,962 shards for Mark, 8 s).
- Bytes may change between hashing and mapping (stated in `provenance.excluded`).
- Attributes registered by code not linked into the executable (user attributes, custom simp sets) are listed as `not_queried`, not reported absent.

## Unsupported or partial declaration information

- Structure/class metadata (field projections, parent structures), `@[implemented_by]`/`@[extern]`, docstrings, declaration ranges, `noncomputable` markers: not exported.
- Shared subterms are expanded (tree, not DAG); `tree_stats.nodes` counts the tree.
- Scan mode: census `not-collected-scan-mode`, attributes `not-queried` (by design).
- `--env-query` with an unresolvable module exits 1 without a receipt (callers treat it as failed).

## Deferred / OPEN

- Toolchains other than 4.35: `.olean` files are toolchain-specific, so `corpus_export` (4.33/4.36 packages) and `production_run` (pinned 4.33) still run the interpreted source under their own `lean`; whether `ExportIR.lean` v2 elaborates under 4.33/4.36 was not tested (no such toolchain here). OPEN.
- Rust ingest JSON depth limit 2048 rejects records deeper than that (fail-closed); Python needs `sys.setrecursionlimit` for depth > ~1000. Phase 03.
- Rust independent SHA-256 recomputation (only Python `hashlib` used). OPEN.
- `corpus_shards.py` still pins the exporter by source digest, not executable digest.
- No claim of complete Lean reconstruction, mathematical equivalence, or corpus-wide compression is made.

## Phase 03 handoff

- Rust `corpus_ops.rs` stores the raw v2 record in `record_json` but has columns only for v1 fields; census, attributes, `kind_status` and `deps_value` are not queryable in SQL.
- JSON depth: decide a bounded iterative parser or a DAG wire form before raising the 2048 limit.
- `check_index_coverage`, ingest accounting and the other TARGET 003 defects are untouched.
- Native exporter throughput is now dominated by import (≈100 ms per batch) and proof JSON size (759 MB for 201 modules); batching and a DAG encoding are the levers.
