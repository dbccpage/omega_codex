# External Caller Impact Audit — `atlas/papers/000_genesis/` Cutover

**AuthorityEffect:** None.
**Status:** Chunk 0.1 Regenerated Per-File Caller Census (`0` external files modified in Chunks 0–4; cutover retargets happen only in Chunk 5).
**Pinned Baseline Checked:** `10f3346a48` (`10f3346a481c132021f9f1745357cba772fbfb43`, pre-Chunk-0 `main`).

This audit records every repository file at pinned baseline `10f3346a48` matching any of the eight legacy substrings: `atlas/papers/000_genesis`, `atlas/archive/000_genesis`, `000_u0_eschaton`, `001_pregenesis_mssn`, `002_sn_mssn`, `003_u1_genesis`, `004_genesis_ongoing`, or `000_genesis`. The complete per-file classification lives in [caller_impact_audit.tsv](caller_impact_audit.tsv) (`419` unique file rows, verified 1-to-1 by [verify_chunk0_custody.py](../code/verify_chunk0_custody.py)).

---

## 1. Aggregate Caller Breakdown (`419` Matching Files at `10f3346a48`)

| Audit Bucket | File Count | Chunk 0–4 Action | Chunk 5 Cutover Action (`caller_impact_audit.tsv`) |
| --- | ---: | --- | --- |
| `editable_active` | `354` | Do not modify | `AUDIT_AND_UPDATE_ACTIVE_CALLERS_CHUNK_5`: retarget broken pointers to unified `paper.md`, `claim_ledger.md`, `lean4/`, `code/`, or `docs/provenance_crosswalk.md` (preserving cited Git commit hashes). |
| `frozen_or_hash_locked` | `34` | Never modify | `KEEP_BYTE_UNTOUCHED` (`prompt.md`, batch receipts, `source_catalog.yaml`, `manifest.json`, `batch.json`, `FROZEN.md`). |
| `internal_000_genesis_other` | `24` | Do not modify | `SUPERSEDE_OR_RETIRE_INSIDE_000_GENESIS_CHUNK_5` inside `atlas/papers/000_genesis/`. |
| `generated_inventory_or_manifest` | `4` | Do not modify | `REGENERATE_AFTER_CHUNK_5_CUTOVER` (`dag/taxonomy/estate_folders.tsv`, `dag/taxonomy/file_estate.tsv`, `dag/taxonomy/summary.json`, `atlas/PROVENANCE.json` [custody note]). |
| `excluded_education_9_out_of_scope` | `2` | Out of scope | `OUT_OF_SCOPE_LEAVE_UNTOUCHED` (`education/9_omega_engine_documentation/`). |
| `internal_000_genesis_tests` | `1` | Do not modify | `RETIRE_WITH_LEGACY_SUBTREES_CHUNK_5` (legacy `code/tests/test_release_retirement.py` retired at cutover; SHA-1 pinned in [provenance_crosswalk.tsv](provenance_crosswalk.tsv)). |
| **Total (`sum of buckets`)** | **`419`** | — | Matches [caller_impact_audit.tsv](caller_impact_audit.tsv) row count (`419` data rows) 1-to-1. |

---

## 2. Editable Active Callers Across All `28` Areas (`354` Files Total, Zero Truncation)

| # | Directory / File Area | Count | Bucket Subtotal Role |
| ---: | --- | ---: | --- |
| 1 | `dag/derivations` | `130` | Active Stage `01`/`02`/`05`/integration derivation cards & READMEs |
| 2 | `education/003_mssn` | `112` | MSS-N curriculum, scripts, level lessons, and correspondence notes |
| 3 | `education/004_u1_genesis` | `38` | U1 reading notes, primitive checks, and pin checks |
| 4 | `education/000_u0_eschaton` | `13` | U0 Eschaton active teaching links |
| 5 | `experiments/0_u0_u1_genesis_results` | `13` | Non-frozen editable docs and `u0_decision_memory/replay.py` |
| 6 | `education/001_pregenesis` | `9` | Pre-Genesis lessons and `check_pre_genesis.py` |
| 7 | `education/002_sn` | `8` | `S(n)` lessons, `check_sn.py`, and mirror context JSONs |
| 8 | `atlas/papers` *(outside `000_genesis/`)* | `4` | `008_proposal_fidelity_protocol/book/00_u0_u1.md` and `004_.../AST-0{1,2,8}_prompt.md` |
| 9 | `fm/lean` | `4` | Includes `fm/lean/physics_file_summaries.json` and module headers |
| 10 | `code/rust` | `3` | Rust check/test callers listed in §3 |
| 11 | `omega_engine_applications/omega_codex_apps/codex_search` | `2` | Search inventory and vector-store workflow tests listed in §3 |
| 12 | `experiments/pfp` | `2` | PFP traceability Rust test and CLI listed in §3 |
| 13 | `.gitattributes` | `1` | Root `.gitattributes` rules |
| 14 | `omega_engine_applications/omega_codex_apps/codex_papers` | `1` | `test_paper_header_schema.py` listed in §3 |
| 15 | `atlas/README.md` | `1` | Root Atlas index link |
| 16 | `atlas/atlas.md` | `1` | Consolidated Atlas monograph reference |
| 17 | `atlas/atlas_change_log.md` | `1` | Atlas change log entry |
| 18 | `atlas/atlas_claim_ledger.md` | `1` | Atlas claim ledger pointer |
| 19 | `dag/README.md` | `1` | DAG overview index |
| 20 | `dag/derivations_layout.md` | `1` | Derivations layout index |
| 21 | `dag/taxonomy` | `1` | Non-TSV taxonomy note/script |
| 22 | `documentation` | `1` | Repository DAG documentation pointer |
| 23 | `education/8_witnessed_difference_programme` | `1` | WDP education pointer |
| 24 | `education/README.md` | `1` | Education overview index |
| 25 | `experiments/hamilton_noether_sources` | `1` | Hamilton-Noether cross-reference |
| 26 | `atlas/papers/006_quantum_mechanics_and_gravity/006_mub` | `1` | MUB derivations cross-reference |
| 27 | `experiments/projection_obstruction` | `1` | Projection obstruction cross-reference |
| 28 | `experiments/riemann_hypo` | `1` | Riemann/GRH cross-reference |
| — | **Sum across all `28` areas** | **`354`** | Equals `editable_active` total (`354`) with `0` omitted files. |

---

## 3. High-Priority Code, Rust, Python, TOML, and JSON Callers (`20` Editable + `1` Internal Test)

All `20` `editable_active` code/config/JSON files in [caller_impact_audit.tsv](caller_impact_audit.tsv) referencing legacy paths/names under `000_genesis`:

1. **Rust checks & tests (`4` files):**
   - `code/rust/checks/checks_g02/bin/check_grade_two_receiver.rs`
   - `code/rust/checks/checks_g03/tests/test_first_50_steps_note.rs`
   - `code/rust/checks/checks_g07/check_cayley_menger_volume.rs`
   - `experiments/pfp/code/rust/tests/core_certifiers/paper_claim_traceability.rs`
2. **Search, Paper Schema & Adversary Python scripts (`4` files):**
   - `omega_engine_applications/omega_codex_apps/codex_papers/kits/test_paper_header_schema.py`
   - `omega_engine_applications/omega_codex_apps/codex_search/atlas/genesis_source_inventory.py`
   - `omega_engine_applications/omega_codex_apps/codex_search/test_vector_store_workflow.py`
   - `experiments/pfp/ops/adversary/entrypoints/report_operation_cli.py`
3. **Lean Lake manifest & summary JSON (`2` files):**
   - `dag/derivations/integration/tfqm/mssn/lakefile.toml`
   - `fm/lean/physics_file_summaries.json`
4. **Education verification scripts & JSON fixtures (`8` files):**
   - `education/001_pregenesis/code/check_pre_genesis.py`
   - `education/002_sn/code/check_sn.py`
   - `education/002_sn/docs/mirror_witnesses_20261204/responses/astra_4_context.request.json`
   - `education/002_sn/docs/mirror_witnesses_20261204/responses/fugu_4_context.request.json`
   - `education/003_mssn/code/check_mssn.py`
   - `education/004_u1_genesis/primitives/code/check_genesis.py`
   - `education/004_u1_genesis/primitives/code/tests/test_genesis_grammar.py`
   - `education/004_u1_genesis/reading_notes/code/check_h3_pin.py`
5. **Root `.gitattributes` & Experiments Replay (`2` files):**
   - `.gitattributes`
   - [experiments/0_u0_u1_genesis_results/u0_decision_memory/replay.py](../../../../experiments/0_u0_u1_genesis_results/u0_decision_memory/replay.py)
6. **Internal Legacy Retirement Test (`1` file, `internal_000_genesis_tests`):**
   - Legacy `atlas/papers/000_genesis/code/tests/test_release_retirement.py` (SHA-1 pinned at `10f3346a48` in [provenance_crosswalk.tsv](provenance_crosswalk.tsv)) — retired alongside legacy `001_pregenesis_mssn/` and `003_u1_genesis/` at cutover.

---

## 4. Separation of Baseline Census vs. Current Tree Verification

Run the committed custody verifier from the repository root to verify both the immutable pre-Chunk-0 caller census (`10f3346a48`) and current working-tree preservation separately:

```sh
python -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers
```

---

## 5. Claim Hygiene Summary

1. **What it supports:** Exhaustive, arithmetics-reconciled `419`-file caller census at pinned baseline `10f3346a48` (`354` `editable_active` paths across `28` areas, `34` `frozen_or_hash_locked`, `24` `internal_000_genesis_other`, `4` `generated_inventory_or_manifest`, `2` `excluded_education_9_out_of_scope`, `1` `internal_000_genesis_tests`), backed per-file by [caller_impact_audit.tsv](caller_impact_audit.tsv).
2. **What it does not support:** Runtime execution of those `20` active code/config callers inside Chunk 0's sparse worktree, or automatic permission to mutate hash-locked artifacts.
3. **Narrowest defensible claim:** Every file matching `000_genesis` or its retired subpaths at `10f3346a48` is assigned one unambiguous Chunk 5 action in [caller_impact_audit.tsv](caller_impact_audit.tsv), with exact arithmetic agreement across buckets and areas.
4. **Next test needed:** Run `python -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers` after every Chunk 0.1 edit to confirm 1-to-1 baseline parity and clean current-tree preservation.
