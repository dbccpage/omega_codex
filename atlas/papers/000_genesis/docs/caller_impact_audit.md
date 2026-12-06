# External Caller Impact Audit — `atlas/papers/000_genesis/` Cutover

**AuthorityEffect:** None.
**Status:** Chunk 0 Caller Census (`0` external files modified in Chunks 0–4; cutover retargets happen only in Chunk 5).
**Baseline Revision:** `origin/main` at `10f3346a48` (`10f3346a481c132021f9f1745357cba772fbfb43`).

This audit records every repository file on `origin/main` matching any of the seven legacy substrings: `atlas/papers/000_genesis`, `atlas/archive/000_genesis`, `000_u0_eschaton`, `001_pregenesis_mssn`, `002_sn_mssn`, `003_u1_genesis`, or `004_genesis_ongoing`.

---

## 1. Aggregate Caller Breakdown (`395` Matching Files on `origin/main`)

| Audit Bucket | File Count | Chunk 0–4 Action | Chunk 5 Cutover Action |
| --- | ---: | --- | --- |
| `editable_active` | `347` | Do not modify | Audit and retarget broken pointers to unified `paper.md`, `claim_ledger.md`, `lean4/`, `code/`, or `docs/provenance_crosswalk.md` (preserving cited Git commit hashes). |
| `frozen_or_hash_locked` | `26` | Never modify | **Keep byte-untouched** (`prompt.md`, batch receipts, `source_catalog.yaml`, `manifest.json`, `batch.json`). |
| `internal_000_genesis_other` | `18` | Do not modify | Retired or replaced inside `atlas/papers/000_genesis/`. |
| `internal_000_genesis_tests` | `1` | Do not modify | `atlas/papers/000_genesis/code/tests/test_release_retirement.py` — retired when legacy `001_pregenesis_mssn/` and `003_u1_genesis/` subtrees are removed in Chunk 5. |
| `generated_inventory_or_manifest` | `2` | Do not modify | Regenerate via `operations/dag/taxonomy/` / repo inventory scripts after Chunk 5 structural cutover (`dag/taxonomy/file_estate.tsv`, `dag/taxonomy/estate_folders.tsv`). |
| `excluded_education_9_out_of_scope` | `2` | Explicitly excluded per prompt | Left untouched (`education/9_omega_engine_documentation/`). |

---

## 2. Editable Active Callers by Area (`347` Files)

| Directory Area | Count | Notes for Chunk 5 Cutover |
| --- | ---: | --- |
| `dag/derivations/` (`01_pregenesis`, `02_genesis`, `05_mssn_sn`, `integration`, `README.md`) | `130` | Update relative citations to retired `000_u0_eschaton` / `001_pregenesis_mssn` / `002_sn_mssn` / `003_u1_genesis` / `004_genesis_ongoing` paths (except read-only `tfqm/` / `FROZEN.md` custody anchors where hash-pinned). |
| `education/003_mssn/` | `112` | Retarget source-correspondence & reading links to unified `paper.md`, `lean4/`, and `docs/provenance_crosswalk.md`. |
| `education/004_u1_genesis/` | `38` | Update references in reading notes and primitive checks (`check_genesis.py`, `test_genesis_grammar.py`, `check_h3_pin.py`). |
| `education/000_u0_eschaton/` | `13` | Update links referencing `000_u0_eschaton` legacy files. |
| [experiments/0_u0_u1_genesis_results/](../../../../experiments/0_u0_u1_genesis_results/README.md) | `13` | Non-prompt editable docs/scripts (excluding the `26` frozen prompt/receipt files) such as `README.md`, `FINDINGS_AND_ROADMAP.md`, `u0_decision_memory/replay.py`. |
| `education/001_pregenesis/` & `education/002_sn/` | `17` (`9` + `8`) | Update `check_pre_genesis.py`, `check_sn.py`, and active lesson links referencing `atlas/archive/000_genesis` or `001_pregenesis_mssn`. |
| `atlas/papers/` (outside `000_genesis/`) | `4` | `atlas/papers/008_proposal_fidelity_protocol/book/00_u0_u1.md` (`000_u0_eschaton`) + `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/prompts_and_outputs/AST-0{1,2,8}_prompt.md` (`004_genesis_ongoing`). *(Note: `atlas/atlas_change_log.md` also matches `004_genesis_ongoing`.)* |
| `fm/lean/` | `4` | Includes `fm/lean/physics_file_summaries.json` + header pointers; distinguish historical pin strings from broken relative imports. |
| `code/rust/` | `3` | **High priority build/test callers** listed in §3 below. |
| `apps/codex_search/` | `2` | **High priority Python test/inventory callers** listed in §3 below. |
| `.gitattributes` | `1` | Root `.gitattributes` rules mentioning `atlas/papers/000_genesis` / `000_u0_eschaton`. |

---

## 3. High-Priority Code, Rust, Python, and Build Callers Requiring Verification Before Chunk 5 Deletion

These executable or build-linked files reference legacy subpaths inside `atlas/papers/000_genesis/` directly and MUST be inspected and updated/verified in Chunk 5 before running `git rm`:

1. **Rust checks & tests (`3` files):**
   - `code/rust/checks/checks_g02/bin/check_grade_two_receiver.rs` (`003_u1_genesis`, `atlas/papers/000_genesis`)
   - `code/rust/checks/checks_g03/tests/test_first_50_steps_note.rs` (`003_u1_genesis`, `atlas/papers/000_genesis`)
   - `code/rust/checks/checks_g07/check_cayley_menger_volume.rs` (`001_pregenesis_mssn`, `atlas/papers/000_genesis`)
2. **Search / Atlas Python scripts & tests (`2` files):**
   - `apps/codex_search/atlas/genesis_source_inventory.py` (`000_u0_eschaton`, `atlas/papers/000_genesis`)
   - `apps/codex_search/test_vector_store_workflow.py` (`atlas/papers/000_genesis`)
3. **Lean Lake manifest (`1` file):**
   - `dag/derivations/integration/tfqm/mssn/lakefile.toml` (`002_sn_mssn`, `atlas/papers/000_genesis`)
4. **Education verification scripts & JSON requests (`8` files):**
   - `education/001_pregenesis/code/check_pre_genesis.py` (`001_pregenesis_mssn`, `atlas/archive/000_genesis`)
   - `education/002_sn/code/check_sn.py` (`001_pregenesis_mssn`, `atlas/archive/000_genesis`)
   - `education/002_sn/docs/mirror_witnesses_20261204/responses/astra_4_context.request.json` (`atlas/archive/000_genesis`)
   - `education/002_sn/docs/mirror_witnesses_20261204/responses/fugu_4_context.request.json` (`atlas/archive/000_genesis`)
   - `education/003_mssn/code/check_mssn.py` (`001_pregenesis_mssn`, `atlas/archive/000_genesis`)
   - `education/004_u1_genesis/primitives/code/check_genesis.py` (`001_pregenesis_mssn`, `atlas/archive/000_genesis`)
   - `education/004_u1_genesis/primitives/code/tests/test_genesis_grammar.py` (`001_pregenesis_mssn`, `atlas/archive/000_genesis`)
   - `education/004_u1_genesis/reading_notes/code/check_h3_pin.py` (`004_genesis_ongoing`, `atlas/archive/000_genesis`)
5. **Experiments replay script & internal retirement test (`2` files):**
   - [experiments/0_u0_u1_genesis_results/u0_decision_memory/replay.py](../../../../experiments/0_u0_u1_genesis_results/u0_decision_memory/replay.py) (`000_u0_eschaton`)
   - [atlas/papers/000_genesis/code/tests/test_release_retirement.py](../code/tests/test_release_retirement.py) (tests refusal behavior on `001_pregenesis_mssn` and `003_u1_genesis`; retires cleanly alongside those folders in Chunk 5).

---

## 4. Frozen / Hash-Locked References (`26` Files — Never Edit)

Every file in this category is hash-pinned or historical evidence under `experiments/0_u0_u1_genesis_results/` (`batch.json`, `manifest.json`, `source_catalog.yaml`, `01_mark-and-reader/`..`08_frozen-genesis/` `prompt.md`, provider answers, and JSON receipts). Note that `test_release_retirement.py` and `01..08` pinned URLs (`5f82485f643f6ed0be130d170f2d2ecac7887490`) already point to immutable commit hashes and must never be mutated.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Exact baseline census (`395` total files across `6` custody buckets on `origin/main` `10f3346a48`) identifying every editable Rust, Python, Lean, TOML, and Markdown caller referencing legacy paths under `atlas/papers/000_genesis/`.
2. **What it does not support:** Runtime execution of the `3` Rust checks or `apps/codex_search/` tests inside Chunk 0's sparse documentation worktree, or automatic permission to edit hash-locked files.
3. **Narrowest defensible claim:** Deleting the legacy subtrees under `atlas/papers/000_genesis/` right now would break up to `16` high-priority code/config callers and `347` total active files unless audited and updated systematically during Chunk 5 — which is why Chunks 0–4 keep all legacy subtrees intact.
4. **Next test needed:** Before Chunk 5 cutover, inspect each of the `16` listed code/config callers and run targeted `cargo test`, `pytest`, and education verification scripts after updating active pointers.
