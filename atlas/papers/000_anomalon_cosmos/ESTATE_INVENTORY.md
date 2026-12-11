# Anomalon Cosmos (`<>` → `ANA-006-COGOPS`) Estate Inventory

**AuthorityEffect:** None.  
**Scope:** Historical baseline inventory at `0f84e12180488bcec74f097e903b8b11d2851739` (`origin/main`, PR #1106) extended with the post-merge `ANA-000`..`ANA-006-COGOPS` directory layout (`ANA-005-LGGR`, `ANA-006-COGOPS`, level-matched `genesis_results` folders, and `provenance/cosmos/`), SHA-256 deduplication audit, twin-crate review (`ooutwire_primitives` vs. `wire_primitives`), `omega_codex_kernels` retirement verification (PR #1085 already merged into `origin/main`), and executed review of the companion runtime/swarm track (`experiments/anomalon/`).

---

The counts below describe the historical checkout. The early Cosmos proofs and checks now live in [Aleph](../../../fm/lean/Aleph/README.md#cosmos-provenance). The [eight original files](https://github.com/dbccpage/omega_codex/tree/4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4/atlas/papers/000_anomalon_cosmos/provenance/cosmos) remain available at the cited revision.

## 1. Pinned Revisions & Clean Branch Baseline

All paths and counts below were measured on `feat/anomalon-cosmos-wdp-reconstruction`, rooted at `0f84e12180488bcec74f097e903b8b11d2851739`:

| Reference / Snapshot | Commit SHA / State | Observed Relationship & Notes |
| --- | --- | --- |
| **Branch Base / `origin/main` / `HEAD`** | `0f84e12180488bcec74f097e903b8b11d2851739` | Current `origin/main` (`Delete education provenance/README and 006_quantum_mechanics_and_gravity references/README (#1106)`). Already includes PR #1085, PR #1097, PR #1103..#1106, `ANA-001-SN` (`lean4/`), `ANA-003-GEN`, and `ANA-004-WDP`. |
| **PR #1085 (`omega_codex_kernels` retirement)** | `50633c1e5bf1e8f16f48290dcf4a71a13d49c581` | Already merged into `origin/main` (`0f84e12180`). Deletes `code/rust/core/omega_codex_kernels/` and removes live `omega_codex_kernels` bindings across `162` files. |
| **Atlas PostgreSQL Snapshot** | `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` | Ancestor snapshot (*"Preserve the upstream MSS and U0 verification updates"*) behind `0f84e12180`. |
| **Base Working Tree State** | Clean tracked tree (`3` unrelated untracked dirs: `.vscode/`, `code/rust/anomalon/`, `experiments/anomalon/`) | All requested estate paths have `tracked == disk` at base `0f84e12180` prior to M1–M6 additions. |

### Snapshot (`a97fc6d1c2`) vs. Disk Checkout (`0f84e12180`) Discrepancies

1. **Lean source root drift:** Atlas snapshot `a97fc6d1c2` cites `lean4/...` paths, whereas on disk at `0f84e12180` the active `Init`-only spine lives under `fm/lean/AnomalonCosmos/` and `fm/lean/Math/WitnessedDifference/`. Meanwhile `ANA-004-WDP/witnessed_difference_programme_claim_ledger.md:1628` cites `lean4/research_programs/wdp_reasoning/`, which on disk lives at `fm/lean/AnomalonCosmos/WdpReasoning/`.
2. **Rust source root drift:** Snapshot `a97fc6d1c2` cites `code/rust/src/...`; live `engine_wdp` sources live directly under `code/rust/wdp/*.rs` (with `tests/derivation_controls/` wired into `--lib` via `code/rust/wdp/lib.rs:422`).
3. **Outline-vs-disk conflict in `atlas/papers/000_anomalon_cosmos/README.md`:** The top-level outline previously marked `ANA-003` as `? (Open Slot)` and `ANA-004_wdp/` as `(tentative; depends on ANA-003)`. On disk at `0f84e12180`, all five directories (`ANA-000-PREGEN`, `ANA-001-SN`, `ANA-002-MSSN`, `ANA-003-GEN`, `ANA-004-WDP`) are tracked and resolve the canonical reading path directly without renumbering.

---

## 2. Tracked vs. Working-Tree Inventory Across Requested Estate (`0f84e12180`)

Baseline counts below are at base `0f84e12180` (excluding `.lake/`, `target/`, `__pycache__/`), with M1/M4/M5/M6 slice additions noted separately:

| Requested Estate Path | Base Tracked (`0f84e12180`) | Base Disk | Status & Role |
| --- | ---: | ---: | --- |
| `atlas/papers/000_anomalon_cosmos/` | `3,617` | `3,617` *(post-merge, excl. `.lake/`/`__pycache__`/`.pytest_cache`: `5,720` across `ANA-000..006` + `provenance` + root docs; `5,728` incl. `.lake/`)* | Extended 7-level home (`ANA-000-PREGEN`..`ANA-006-COGOPS` + `provenance/cosmos/`); `3,617` reflects pre-merge `0f84e12180` baseline for `ANA-000..004`. |
| `dag/derivations/` | `11,412` | `11,412` | Derivation DAG dossiers (`47` subdirectories + root `CLAIM_LEDGER.md`, `FILE_RECEIPTS.tsv`, `lean_receipt_relocations.json`, `qm_problem_and_proof_atlas.md`, `README.md`). |
| `fm/lean/AnomalonCosmos/` | `698` | `698` | Active `Init`-only Lean `v4.33.0` spine (`74` top-level `.lean` files + `U0/` `31`, `U1/` `258`, `WitnessedDifference/` `207`, `loose_files/` `57`, `CognitiveWarfare/` `34`, `Research/` `12`, `AlphaEngine/` `5`, `WdpReasoning/` `4`, `Imported/` `3`, `LGGR/` `3`, `ExternalHosts/` `2`, `Authorization/` `1`; + M4 `CosmosSpineChecks.lean`, `BinaryCoordinates.lean`, and `6` `WitnessedDifference/` forwarders: `lake build AnomalonCosmos` `101` jobs PASS). |
| `fm/lean/Math/WitnessedDifference/` | `289` | `289` | Includes `PointingFloor.lean` (imported by `AnomalonCosmos/Beginning.lean`). |
| `experiments/0_u0_u1_genesis_results/` | `162` | `162` *(post-merge: `91` remain after moving `_archive`, `u0_decision_memory`, `authorization_incompleteness`, `0_jeremys_insanity/cosmos`)* | `GENESIS.md`, `reading_path/00..06`, `0_jeremys_insanity/` (`ASI`, `0_woland_retinue_solver.md`, `README.md`), `finite_record_controls/`, `01..06`. |
| `code/rust/wdp/` (`engine_wdp`) | `416` | `416` | Primary live WDP crate (`autotests = false`, `autobins = false`, `154` modules in `tests/derivation_controls/` + `tests/{test_finite_routing,test_question_preserving_encoding}.rs`; + M1 `pregenesis_owe05_slice.rs` & M5 `wdp_discriminating_e2e.rs`, `reconstruction_certificate_guard.rs`: `859` lib + `4` + `4` + `9` + `3` tests PASS). |
| `code/rust/genesis_tm/` (`tfqm_genesis_tm`) | `3` | `3` | `Cargo.toml`, `build.rs`, `genesis_tm.rs` (`18` tests PASS: exact semi-Thue / TM0 bounded reachability). |
| `code/rust/presentation/` | `20` | `20` | `mod.rs`, `sameness.rs` (`FinPres`, `SamenessRun`, `decide_same`), `completions/` (`6` files), `observers/` (`11` files). |
| `code/rust/comparison_propagation.rs` | `1` | `1` | Exported by `code/rust/lib.rs`; exact rational `psd_factor` and closed-carrier propagation. |
| `code/rust/reconstruction_certificate.rs` | `1` | `1` | Exported by `code/rust/lib.rs:542` (`DER-9163`); accepts nondegenerate symmetric forms **including indefinite forms**; verified directly via `engine_wdp --test reconstruction_certificate_guard` (`4` passed). |
| `code/rust/lggr_recovery.rs` + `code/rust/lggr/` | `1` + `57` | `1` + `57` | Re-export chain: `code/rust/lib.rs:540` → `lggr_recovery.rs` → `lggr/recovery/mod.rs` → `lggr/recovery/batch01/` (`cochains`, `completion`, `finite`, `histories`, `holonomy`, `host`, `mod`, `reports`). `lggr/lib.rs` and `lggr/Cargo.toml` (`lggr_derivations`) are clean of `omega_codex_kernels` on `0f84e12180`. |
| `code/rust/core/ooutwire_primitives/` | `77` | `77` | Workspace member (`omega_ooutwire_primitives`, `Cargo.toml:55`); re-exported at `wdp/lib.rs` tail as `pub use omega_ooutwire_primitives as primitives;`. |
| `code/rust/core/wire_primitives/` | `71` | `71` | Workspace member (`engine_wire_primitives`, `Cargo.toml:48, 116`); imported directly by `wdp/{genesis_construction,genesis_questions,genesis_report_runtime}.rs`. |
| `code/rust/core/measurement/` | `9` | `9` | Workspace member (`engine_measurement`); `lib.rs` (`137` lines) + `affine_calibration`, `finite_response`, `finite_chain_clock`, `documentary_traceability`, access/envelope/kernel. |
| `code/rust/core/kernel/` | `16` | `16` | Workspace member (`engine_kernel`); Tier-0 substrate (`exact`, `digest`, `interval`, `obligation`, `observation_partition`, `observer`, `parity`, `receipt_envelope`). |
| `code/rust/core/omega_codex_kernels/` | `0` | `0` | **Retired & removed in PR #1085 (`50633c1e5b`)**, already merged on `origin/main` (`0f84e12180`). Zero live files or Cargo bindings remain. |
| `code/rust/auth_incompleteness/` | `10` | `10` | Tracked workspace member (`code/rust/Cargo.toml:71`, `10` files: `Cargo.toml`, `Cargo.lock`, `build.rs`, `carrier_candidates.rs`, `lib.rs`, `main.rs`, `replay_packet.rs`, `strict_json.rs`, `tests/{carrier_candidates,replay_packet}.rs`). |
| `atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/` *(formerly `004_cognitive_warfare_and_limits_of_knowing/`)* | `1,657` | `1,657` | Merged into the Cosmos Spine as Level 6 (`010`–`247`, `institutional_darkening/`, `institutional_knowledge_transfer/`). |
| `atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/` *(formerly `005_local_green_global_red_lggr/`)* | `370` | `370` | Merged into the Cosmos Spine as Level 5 (LGGR Volumes I–VIII + chord-square controls). |

### Breakdown of `atlas/papers/000_anomalon_cosmos/` Subdirectories (Post-Merge Counts alongside `0f84e12180` Baseline)

| Subdirectory | Top Files | `lean4/` | `code/` | `docs/` | `education/` | `toolchain` / Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `ANA-000-PREGEN/` | `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md` (`3`) | `5` (`PreGenesisOwe05Bridge.lean`, `lakefile.toml`, etc.) | `2` | `1` (`pre_genesis_sources_and_listed_history.md`; prior `u0_eschaton_archive/` removed) | `20` (`sources/` `3`, `audio_transcripts/` `5`, `code/` `2`, `lean4/` `4`, chapters `01..05` + `README.md` `6`; `curriculum/` & `levels/` removed) | `41` non-build files on disk (`49` incl. `.lake/build/`), plus top-level `levels/` (`6`), `grammar/` (`3`), `rewriting/` (`1`); `leanprover/lean4:v4.33.0` (`Init`-only). |
| `ANA-001-SN/` | `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md` | `9` (`SnArithmetic.lean`, `SnCarrier.lean`, `SnOffImage.lean`, `SnSyntax.lean`, `SnTheorems.lean`, `MirrorWitnessTransport.lean`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`) | `2` | `3` (`ANA-001_Sn.md`, `ANA-001_Sn_Suite.zip`, `signed_sum_audit.md`) | `157` | `175` total files on disk; archived suite (`14` modules, `416` public theorems) in `ANA-001_Sn_Suite.zip` under `v4.33.0`. |
| `ANA-002-MSSN/` | `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md` | `1` (`.gitkeep`) | `2` | `1` | `346` (`25` `.lean` incl. `MssnObstructionDetector.lean`, `grammar/mssn.ebnf`, `92` `.py`) | `353` total files on disk; sources in `dag/derivations/05_mssn_sn/tfq_0528..0535` + `Ch03`/`Ch04`. |
| `ANA-003-GEN/` | `paper.md`, `claim_ledger.md`, `change_log.md`, `README.md` | `9` (`GenesisAtlas/Ch01..Ch08`, `Audit_AllAxioms.lean`) | `13` (`verify_atlas_bindings.py`, controls, tests) | `13` (incl. `docs/u0_decision_memory/`, `5` files) | `348` | `387` files excl. `__pycache__` (`407` incl. cache); `48` `GCA-*` claims, `255` theorems (`v4.33.0`, `0 Classical.choice`, `0 sorry`), `18` Python unit tests. |
| `ANA-004-WDP/` | `18` root files (`witnessed_difference_programme.md`, `witnessed_difference_programme_claim_ledger.md`, `CONTENTS.md`, `contents.yaml`, `SHA256SUMS`, `verify_deposit.py`, etc.) | `192` (`126` under `WitnessedDifference/`) | `1,135` | `1,013` (incl. `docs/authorization_incompleteness/`, `48` files) | `329` | `2,726` files excl. `__pycache__`; edition `2.4.5`; `154` `WDP-CH*` + `WDP-R12/R13` + `WDP-RSN-01..12` + `75` `GEN-WDP-*` + `O01..O05`. `lean4/` pins **`leanprover/lean4:v4.35.0`** + Mathlib **`56a005855ea17e0b0958f73ec801ae140b0a1679`**. |
| `ANA-005-LGGR/` | `README.md`, `local_green_global_red_monograph_index.md`, chord-square controls (`010`..`080`) | `v4.33.1` / `v4.34.0-rc1` (`010`..`060`) | Vol. `010`..`080` Python checks & tests | Deposit manifests & `SHA256SUMS` | — | `370` total files on disk; merged from `atlas/papers/005_local_green_global_red_lggr/`. |
| `ANA-006-COGOPS/` | `README.md`, `reading_guide.md`, `verify_papers_009_010.py` (`010`..`247`, `institutional_*`) | Embedded Limits / `WarrantAndDeception` / `SituatedInquiry` | `100`..`120` checks & audit harnesses | Receipts, reviews & source inputs | — | `1,657` total files on disk; merged from `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/`. |
| `provenance/` | `cosmos/cosmos.md`, `cosmos/Anomalon.lean` | Early Cosmos formalization (`Anomalon.lean`) | — | Genesis provenance records | — | `8` total files on disk under `provenance/cosmos/`; relocated from `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/`. |

---

## 3. Twin-Crate Review: `ooutwire_primitives` vs. `wire_primitives`

A byte-level SHA-256 comparison across all files in `code/rust/core/ooutwire_primitives/` (`77` files) and `code/rust/core/wire_primitives/` (`71` files) on `0f84e12180` establishes:

| Metric | All Files | `.rs` Files Only |
| --- | ---: | ---: |
| Shared relative paths | `69` | `68` |
| Byte-identical (`SHA-256` match) | **`0`** | **`0`** |
| Differing shared paths | **`69`** | **`68`** |
| Unique to `ooutwire_primitives` | **`8`** (`RECEIPT.txt`, `engine.rs`, `fixtures/po000_mechanization_run.json`, `tests/{genesis_fidelity,mechanization_cross_check,review_adversaries,review_gauge_adversaries,verify_receipt}.rs`) | **`6`** (`engine.rs` + `5` `tests/*.rs`) |
| Unique to `wire_primitives` | **`2`** (`fold_engine.rs`, `receipts/alpha_projection_obstruction.txt`) | **`1`** (`fold_engine.rs`) |

### Behavioral & API Divergence Summary

- **Core primitive parity & structural divergence:** All `68` shared `.rs` primitive modules (`token`, `mark`, `regime`, `event`, `admission`, `replay`, `hash`, `supply`, `imposition`, `retention`, `certification`, `census`, etc.) share **identical primitive logic**, differing in `// Origin:` / `// Claim:` headers and crate docstrings.
- **Package, engine, & binary naming:** `ooutwire_primitives` declares package `omega_ooutwire_primitives` with `pub mod engine;` (`pub struct Core<O: Outside>`), `[[bin]] omega`, `[[bin]] po000`, `[[bin]] verify_po000`, `RECEIPT.txt` (`"core_exact"`), `fixtures/po000_mechanization_run.json`, and `5` `[[test]]` suites; `wire_primitives` declares package `engine_wire_primitives` (`autobins = false`, `autoexamples = false`, `autotests = false`, `doctest = false`) with `pub mod fold_engine;` (`pub struct FoldEngine<O: Outside>`), `[[bin]] fold_engine`, `[[bin]] po000`, `[[bin]] verify_po000`, `receipts/alpha_projection_obstruction.txt` (`"omega_exact"`), and omits the `5` integration tests.
- **Origin & URN claims:** `ooutwire_primitives/lib.rs` carries `urn:core:crates_rs:core-ooutwire-primitives:lib:l4-production-boundary:v1`; `wire_primitives/lib.rs` carries `// Origin: vendor/engine/engine_wire_primitives/src/lib.rs` and `urn:omega:crates_rs:omega-wire-primitives:lib:l4-production-boundary:v1`.
- **Live `engine_wdp` nominal-type split:** Both crates remain active workspace members in `code/rust/Cargo.toml` (`48`, `55`, `116`). Inside `code/rust/wdp/`:
  - `wdp/lib.rs` exposes `pub use omega_ooutwire_primitives as primitives;`
  - `wdp/genesis_construction.rs:8`, `wdp/genesis_questions.rs:21`, `wdp/genesis_report_runtime.rs:16`, and `wdp/examples/genesis_construction.rs:2` import `engine_wire_primitives::{admission, event::Event, mark::Mark, regime::Regime, token::Token}`.
  - Because `omega_ooutwire_primitives::event::Event` and `engine_wire_primitives::event::Event` are distinct nominal Rust types from separate crates, callers cannot pass `engine_wdp::primitives::event::Event` into `genesis_questions::History` or `genesis_construction`. Both crates are intentionally retained without bulk deletion.

---

## 4. `omega_codex_kernels` Retirement Status (PR #1085 on `0f84e12180`)

- **PR #1085 (`50633c1e5bf1e8f16f48290dcf4a71a13d49c581`):** *"Remove the deleted omega_codex_kernels package from live bindings (#1085)"* is **already merged** in `origin/main` (`0f84e12180488bcec74f097e903b8b11d2851739`).
- `code/rust/core/omega_codex_kernels/` is **absent** from disk and Git (`0` tracked files), `code/rust/Cargo.toml` has `0` references, `code/rust/lggr/` (`lggr_derivations`) has `0` references, and `atlas/papers/000_anomalon_cosmos/` has `0` live bindings to `omega_codex_kernels`.
- `code/rust/reconstruction_certificate.rs` (`DER-9163`, exported by `code/rust/lib.rs:542`) was detached from `tests/port/` by PR #1085; M5 verifies it directly via `engine_wdp --test reconstruction_certificate_guard` (`4` passed) without modifying `code/rust/Cargo.toml` or `tests/port/`.
- Historical references in archived prose/manifests stay pinned as historical provenance only and never bind live targets.

---

## 5. Provenance Grouping & Generated Artifacts

### Group A — Mechanized `Init`-Only Lean `v4.33.0` Spine (Authoritative Core)

- `ANA-000-PREGEN/lean4/PreGenesisOwe05Bridge.lean` (`v4.33.0`, `Init`-only, M1).
- `ANA-001-SN/docs/ANA-001_Sn_Suite.zip` (`60` zip entries, `14` `.lean` modules under `Anomalon/ANA001/`, `v4.33.0`, `Init`-only, `-DwarningAsError=true`) + `ANA-001-SN/lean4/` (`9` integrated files):
  - `verification/receipt.json`: `status: "PASS"`, `416` explicit public source theorems + `492` Lean-generated support constants = `908` audited (`0` custom axioms, `0 sorryAx`, `0 Classical.choice`; `201` no axioms, `39` `propext`, `42` `Quot.sound`, `134` `propext + Quot.sound`), `7` finite Python cross-checks `PASS`.
  - Key SHA-256 digests in `receipt.json`: `verify.py` = `6855f498382208e20fe2101d613ebd7ff2e879e740272d6eef090eef0b40a0c9`; `environment_audit.stdout.txt` = `bd4a430d3753ab2f4cb88a0055b7a929cb3d05887d83422fabb623166dedbde0`; `axiom_audit.stdout.txt` = `de6f0af561fcc496b0c733eba67c5a0c2b54f9277707692573ab8d36b9dbed9a`.
- `ANA-003-GEN/lean4/GenesisAtlas/` (`Ch01`–`Ch08` + `Audit_AllAxioms.lean`, `255` theorems, `v4.33.0`, `Init`-only, `0 Classical.choice`, `0 sorry`).
- `fm/lean/AnomalonCosmos/` (`698` base files + M4 `CosmosSpineChecks.lean`, `loose_files/BinaryCoordinates.lean`, and `6` `WitnessedDifference/` forwarders) and `fm/lean/Math/WitnessedDifference/PointingFloor.lean` (`v4.33.0`, `lake build AnomalonCosmos`: `101` jobs PASS).

### Group B — Executable Rust Workspace Crates

- `engine_wdp` (`code/rust/wdp/`), `tfqm_genesis_tm` (`code/rust/genesis_tm/`), `engine_wire_primitives` (`code/rust/core/wire_primitives/`), `omega_ooutwire_primitives` (`code/rust/core/ooutwire_primitives/`), `engine_measurement` (`code/rust/core/measurement/`), `engine_kernel` (`code/rust/core/kernel/`), `auth_incompleteness` (`code/rust/auth_incompleteness/`), plus `code/rust/{presentation,comparison_propagation.rs,reconstruction_certificate.rs,lggr_recovery.rs}`.
- Compile-time source pinning: `wdp/question_preserving_encoding.rs:22-56` hashes `tests/test_question_preserving_encoding.rs` (plus `question_preserving_encoding.rs`, `examples/question_preserving_encoding.rs`, `finite_report_query.rs`, `gamma2.rs`, `Cargo.lock`) via `include_bytes!`; `wdp/genesis_report_runtime.rs:30-43` hashes `fixtures/genesis_derivation/{model.py,observe.py}` via `include_bytes!`.

### Group C — Generated Receipt Tables, Crosswalks & Duplicate Clusters

- `experiments/0_u0_u1_genesis_results/GENESIS.md`: `526`-node snapshot (`439 DERIVED`, `77 OWED`, `10 IMAGINED`); receipt tables generated from `dag/derivation_dag.json` by `tools/atlas_receipts/src/main.rs`.
- Across the 4 primary non-Rust trees (`atlas/papers/000_anomalon_cosmos/`, `dag/derivations/`, `fm/lean/AnomalonCosmos/`, `experiments/0_u0_u1_genesis_results/`), SHA-256 deduplication finds `394` non-empty duplicate hash groups, dominated by `ANA-004-WDP/code/derivation_controls/*/__init__.py` (`59x`, `53x`), `dag/derivations/01_pregenesis/owe_200/*/replay.py` (`13x`), `ANA-004-WDP/docs/03_deletion_and_archive/source_archive/coda_component_packages/*/` shared deposit scripts/licenses/toolchains (`5x`–`11x`), `dag/derivations/06_wdp/lggr_*` audit logs (`9x`, `5x`), and `normal_form_contract_schema.yaml` (`4x` across `ANA-001`..`ANA-004` education folders).

### Group D — Relocated Archive & Read-Only Provenance Inputs

- `_genesis_lean.zip` (`C:/Users/a343o/.gemini/antigravity/brain/700bd40b-ae65-4bd2-8e96-89f61862125b/.user_uploaded/media_1796654104166_62d45b47.zip`): `4,309` file entries (`4,278` under `_genesis_lean/omega_codex/`, `31` under `_genesis_lean/genesis-714b18feb4bf/`; `4,280` `.lean`, `18` `.py`, `4` `.md`, `3` `.json`, `3` `.pyc`, `1` `.olean`), including UUID-suffixed session snapshots. Treated strictly as read-only background provenance.
- `ANA-006-COGOPS/` (relocated from `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/`, `1,657` files across `010`–`247`, `institutional_*`, and `verify_papers_009_010.py`): merged onto the Cosmos Spine as Level 6 while keeping frozen SHA-256 receipts (`reading_edition.json`, `institutional_knowledge_transfer/receipts/*.json`) unchanged.

---

## 6. Explicitly Unavailable, Unread, or Excluded Boundaries

| Artifact / Scope | Status | Exact Reason |
| --- | --- | --- |
| `ANA-004-WDP/lean4/` (`WitnessedDifference`, Mathlib build) | **EXCLUDED FROM `v4.33.0` REBUILD** | Pins **`leanprover/lean4:v4.35.0`** (`lean-toolchain`) + Mathlib **`56a005855ea17e0b0958f73ec801ae140b0a1679`** (`lakefile.lean`), while `README.md` documents historical `v4.33.1` + Mathlib `0df444a360` and the Windows 260-char path ceiling / offline Mathlib cache block in-place builds. Audited via `lean4/claim_map.md`, `lean4/axiom_report.txt`, and `witnessed_difference_programme_claim_ledger.md` rather than rebuilt under `v4.33.0`. |
| `tests/port/` against `reconstruction_certificate.rs` on `origin/main` (`0f84e12180`) | **EXCLUDED / DETACHED BY PR #1085** | PR #1085 stripped `omega_codex_kernels` from `tests/port/` without reattaching `code/rust/lib.rs`. Verified via live `engine_wdp --test reconstruction_certificate_guard` without modifying `code/rust/Cargo.toml` or `tests/port/`. |
| `ANA-004-WDP` full `docs/`, `1,135` `code/`, and `witnessed_difference_programme.md` prose | **INDEXED AT REGISTER/MANIFEST LEVEL** | Read via `CONTENTS.md`, `witnessed_difference_programme_claim_ledger.md` (`154` canonical + `WDP-R12/R13` + `WDP-RSN-01..12`), `docs/04_roadmap_and_gaps/genesis_bridge_register.md` (`GEN-WDP-01..75` + `O01..O05`), `docs/01_substantiated/wd2_claim_ledger.md`, and targeted Rust/Lean sources; not every individual appendix file in `docs/` was read line-by-line. |
| `dag/derivations/` (`11,412` files) | **SLICED BY CANONICAL BAND** | Audited selectively across `01_pregenesis`, `02_genesis_original_open`, `03_finite_obstruction`, `04_authorization`, `05_mssn_sn` (`tfq_0510..0535`), `06_wdp`, and `owe_05_occurrence_license`; downstream `tfqm` (`4,282` files), `10..28` physics/QM bands stay deferred outside this reconstruction. |
| `_genesis_lean.zip` (`4,309` entries) & full `ANA-005-LGGR/` / `ANA-006-COGOPS/` bodies | **INDEXED AT ARCHIVE/README LEVEL** | Inventoried at directory and verifier-caller level; individual sub-paper appendices were not read line-by-line beyond moved index/caller files. |

---

## 7. Active Runtime & Swarm Companion Track (`experiments/anomalon/`, `880` files)

Executed review of [`experiments/anomalon/README.md`](../../../experiments/anomalon/README.md) (Moscow 7-component decomposition plus [`experiments/anomalon/swarm/README.md`](../../../experiments/anomalon/swarm/README.md)):

| Suite / Entrypoint | Observed Result | Drift / Blocking Cause |
| --- | --- | --- |
| `experiments/anomalon/tests` | **7 passed** (`exit = 0`) | Clean pass against `wave0_spine_lock.json` and `code/rust/anomalon/inventory.tsv`. |
| `experiments/anomalon/cog_ops/tests` | **6 passed** (`exit = 0`) | Clean pass. |
| `experiments/anomalon/eis/tests` | **18 passed, 1 failed** (`exit = 1`) | `test_decomposition_manifest_parses_and_matches_exact_disk_counts` failed on missing `code/rust/anomalon/crates_rs/pfp_immune`. |
| `experiments/anomalon/operads/tests` | **4 passed, 1 failed** (`exit = 1`) | `test_decomposition_manifest_schema_paths_and_counts` failed on `raw_disk_file_count`: asserted `2273 == 2349`. |
| `experiments/anomalon/operating_system/tests` | **5 passed, 1 failed** (`exit = 1`) | `test_decomposition_manifest_schema_and_exact_disk_counts` failed on missing `code/rust/anomalon/crates_rs/omega_task_harness`. |
| `experiments/anomalon/pciv/tests` | **3 passed, 1 failed** (`exit = 1`) | `test_decomposition_manifest_schema_and_exact_disk_counts` failed on missing `code/rust/anomalon/crates_rs/omega_prompt_workbench`. |
| `experiments/anomalon/pfp/tests` | **4 passed, 1 failed** (`exit = 1`) | `test_decomposition_manifest_schema_exact_paths_and_disk_counts` failed on `code/rust/protocol/pfp_operads`: asserted `174 == 170`. |
| `experiments/anomalon/woland/tests` | **4 passed, 1 failed** (`exit = 1`) | `test_decomposition_manifest_schema_and_exact_disk_counts` failed on `('code/rust/anomalon/crates_rs/omega_woland', 0)` vs `128`. |
| `experiments/anomalon/swarm/code/replay.py` | **`exit = 0`** | Emitted JSON with `"authority_effect": "None"` and `"target_cards_through_length_five": 63`. |
| Root sweep `pytest experiments/anomalon` | **9 collection errors** (`exit = 1`) | `experiments/anomalon/architecture_review/099_project_anomalon/` hits legacy `code.*` module collisions, missing `experiments/omega_engine_research_papers/...`, and missing `omega_engine_pfp`. |
