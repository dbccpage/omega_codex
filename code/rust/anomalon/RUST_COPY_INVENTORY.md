# Anomalon Rust Code Copy Inventory

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This inventory holds on direct byte-for-byte comparison between the sibling checkout at `C:\Users\a343o\source\repos\anomalon` (commit `5b766e181b8d00f8dcfd88a8e36a2a45ca412497`, `origin/main` `#1790`, checked out externally in `C:\Users\a343o\source\repos\anomalon` at `2026-12-08T00:43:21Z`, superseding the Stage-1 baseline commit `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`) and the copied files under `code/rust/anomalon/` in `c:\Users\a343o\source\repos\omega_codex_1`, evaluated against existing crates under `code/rust/`. The per-file SHA-256 and byte-length ledger is recorded in [`inventory.tsv`](inventory.tsv).

---

## 1. Copy Scope & Methodology

This Phase 1 snapshot copies Rust crates, missing crate modules, test suites, root workspace reference files, and Swarm3 archival pilot Rust artifacts from `C:\Users\a343o\source\repos\anomalon` into `code/rust/anomalon/` as-is, preserving exact bytes without wiring them into `code/rust/Cargo.toml` or `code/rust/Cargo.lock`.

- **Source exclusion filter:** Excluded `target/`, `.git/`, `.lake/`, `.venv/`, `node_modules/`, and `__pycache__/` directories. Zero build artifacts or VCS metadata directories were copied.
- **Workspace isolation:** `code/rust/Cargo.toml`, `code/rust/Cargo.lock`, and all pre-existing files in `code/rust/` outside `code/rust/anomalon/` remain unmodified.
- **Repo-wide Rust scan in `C:\Users\a343o\source\repos\anomalon`:** Scanning the entire source checkout outside excluded directories yielded `3,497` Rust-related files (`.rs`, `Cargo.toml`, `Cargo.lock`, and `.rs.*` text references):
  - `3,459` under `[EXTERNAL_ANOMALON] omega_engine/crates_rs/`
  - `37` under `[EXTERNAL_ANOMALON] omega_engine_ppo/architecture_review/swarm3/` (copied under `experiments/anomalon/moscow/woland_v0000/swarm3_pilots/`, relocated from `code/rust/anomalon/swarm3_pilots/`)
  - `1` text reference `[EXTERNAL_ANOMALON] omega_engine_pfp/workflows/wf0002/reference/ddc_alphabet.rs.txt`, which already has a counterpart in `omega_codex_1` at `experiments/pfp/pfp/workflows/wf0002/reference/ddc_alphabet.rs.txt` and was therefore not duplicated here.
- **Comparison rule for matched crates and matched test subdirs:**
  - Out of `53` remaining non-test crates from `[EXTERNAL_ANOMALON] omega_engine/crates_rs/` (`alpha_engine`, `omega_quantum_physics`, and `omega_mub` were deleted by user request after Wave 1, removing `42` files and updating the retained total from `1,274` to `1,232`), `12` crates have no counterpart crate in `code/rust/` (`absent_crate`), `2` runtime crates (`omega_engines`, `omega_symbol_game_runtime`) have diverged counterparts under `code/rust/runtime/` and are included as dependency snapshots for `omega_symbol_game` (`matched_but_diverged_snapshot`), and `39` crates match counterparts in `code/rust/`.
  - Across the remaining matched crates, `15` `.rs` files (`omega_contracts`, `omega_operad_canon`, `omega_policy`, `omega_solvers`, `omega_wdp`, `pfp_immune`, `pfp_operads`) correspond to `16` copied `matched_crate_missing_file` items (`omega_quantum_physics` `1` file and `omega_mub` `26` files removed; `pfp_immune/src/lib.rs` included).
  - Across the `57` subdirectories of `[EXTERNAL_ANOMALON] omega_engine/crates_rs/tests/`, `20` directories represent absent-crate, shared workspace, or diverged-snapshot test suites (`18` `absent_crate_or_shared_test` directories plus `tests/Cargo.toml`, and `2` `matched_but_diverged_snapshot_test` directories), while the remaining `37` matched-crate test directories yield `404` `.rs` test files whose basenames are absent across `code/rust/` (`matched_crate_missing_test`).

---

## 2. Category Breakdown

Every copied file under `code/rust/anomalon/` (excluding `inventory.tsv` and `RUST_COPY_INVENTORY.md`) corresponds 1-to-1 with a row in [`inventory.tsv`](inventory.tsv).

| Category | Description | Files | `.rs` Files | Total Bytes |
|---|---|---:|---:|---:|
| `workspace_reference_snapshot` | Reference `Cargo.toml` and `Cargo.lock` from `[EXTERNAL_ANOMALON] omega_engine/crates_rs/` | 2 | 0 | 77,788 |
| `absent_root_file` | Root Rust files in `[EXTERNAL_ANOMALON] omega_engine/crates_rs/` absent from `code/rust/` | 2 | 2 | 46,266 |
| `absent_crate` | 12 full non-test crates absent from `code/rust/` (`alpha_engine` deleted post-Wave 1) | 370 | 348 | 13,929,868 |
| `matched_but_diverged_snapshot` | 2 diverged runtime snapshot crates (`omega_engines`, `omega_symbol_game_runtime`) | 121 | 111 | 2,887,635 |
| `matched_crate_missing_file` | 16 missing `.rs` files across 7 matched crates (`omega_quantum_physics`, `omega_mub` deleted post-Wave 1) | 16 | 16 | 180,508 |
| `absent_crate_or_shared_test` | `tests/Cargo.toml` + 18 absent-crate/shared workspace test subdirectories | 245 | 175 | 22,579,974 |
| `matched_but_diverged_snapshot_test` | 2 diverged runtime test subdirectories (`tests/omega_engines`, `tests/omega_symbol_game_runtime`) | 35 | 32 | 1,143,746 |
| `matched_crate_missing_test` | 404 missing-basename `.rs` test files across 37 matched-crate test subdirectories | 404 | 404 | 5,773,683 |
| `swarm3_pilot_archive` | 2 Swarm3 pilot Rust crates + 27 run `.rs` snippets under `experiments/anomalon/moscow/woland_v0000/swarm3_pilots/` | 37 | 33 | 242,420 |
| **Total** | **All retained copied artifacts under `code/rust/anomalon/`** | **1,232** | **1,121** | **46,861,888** |

---

## 3. Root Files & Snapshot Crates

### 3.1 Workspace Reference & Root Files (`crates_rs/`)

| Destination Path | Source Path (`[EXTERNAL_ANOMALON]`) | Category | Bytes |
|---|---|---|---:|
| `code/rust/anomalon/crates_rs/Cargo.toml` | `omega_engine/crates_rs/Cargo.toml` | `workspace_reference_snapshot` | 1,627 |
| `code/rust/anomalon/crates_rs/Cargo.lock` | `omega_engine/crates_rs/Cargo.lock` | `workspace_reference_snapshot` | 76,161 |
| `code/rust/anomalon/crates_rs/contract_shapes_build.rs` | `omega_engine/crates_rs/contract_shapes_build.rs` | `absent_root_file` | 28,860 |
| `code/rust/anomalon/crates_rs/jcs_subset.rs` | `omega_engine/crates_rs/jcs_subset.rs` | `absent_root_file` | 17,406 |

### 3.2 Thirteen Absent Non-Test Crates (`absent_crate`)

| Crate | Destination Root | Files | `.rs` Files | Bytes |
|---|---|---:|---:|---:|
| `alpha_engine` | `code/rust/anomalon/crates_rs/alpha_engine/` | 15 | 13 | 87,590 |
| `omega_context_verify` | `code/rust/anomalon/crates_rs/omega_context_verify/` | 4 | 3 | 56,062 |
| `omega_id_run` | `code/rust/anomalon/crates_rs/omega_id_run/` | 6 | 5 | 146,568 |
| `omega_language_census` | `code/rust/anomalon/crates_rs/omega_language_census/` | 6 | 5 | 34,036 |
| `omega_mcp_client` | `code/rust/anomalon/crates_rs/omega_mcp_client/` | 5 | 4 | 39,523 |
| `omega_prompt_workbench` | `code/rust/anomalon/crates_rs/omega_prompt_workbench/` | 22 | 19 | 374,924 |
| `omega_search` | `code/rust/anomalon/crates_rs/omega_search/` | 27 | 26 | 225,932 |
| `omega_symbol_game` | `code/rust/anomalon/crates_rs/omega_symbol_game/` | 131 | 129 | 2,248,169 |
| `omega_task_harness` | `code/rust/anomalon/crates_rs/omega_task_harness/` | 7 | 6 | 103,795 |
| `omega_terminalizers` | `code/rust/anomalon/crates_rs/omega_terminalizers/` | 3 | 2 | 10,768 |
| `omega_wdp_action_host` | `code/rust/anomalon/crates_rs/omega_wdp_action_host/` | 2 | 1 | 2,264 |
| `omega_woland` | `code/rust/anomalon/crates_rs/omega_woland/` | 128 | 123 | 10,455,352 |
| `omega_woland_bench` | `code/rust/anomalon/crates_rs/omega_woland_bench/` | 29 | 25 | 232,475 |
| **Subtotal** | | **385** | **361** | **14,017,458** |

### 3.3 Two Diverged Runtime Snapshot Crates (`matched_but_diverged_snapshot`)

These two crates have counterparts in `code/rust/runtime/` (`code/rust/runtime/runtime/` and `code/rust/runtime/symbol_host_runtime/`). They are copied into `code/rust/anomalon/crates_rs/` strictly as dependency reference snapshots for `omega_symbol_game` and `omega_woland`.

| Crate | `code/rust/` Counterpart | Files | `.rs` Files | Bytes | Notes |
|---|---|---:|---:|---:|---|
| `omega_engines` | `code/rust/runtime/runtime/` | 41 | 39 | 706,277 | Diverged `omega_` vs `engine_` naming and `src/` layout; includes `src/prompt_intake_engine.rs.parked` |
| `omega_symbol_game_runtime` | `code/rust/runtime/symbol_host_runtime/` | 80 | 72 | 2,181,358 | Includes `src/symbol_game_host.rs` (absent from `code/rust/runtime/symbol_host_runtime/`) and `#1778` `MANDATORY_FORBIDDEN_CONSTRUCTS` in `src/lean_verify.rs` |
| **Subtotal** | | **121** | **111** | **2,887,635** | |

---

## 4. Missing `.rs` Files Across Matched Crates (`matched_crate_missing_file`)

Across the `41` matched crates, `9` crates contained `43` missing `.rs` files (`42` basenames absent across `code/rust/`, plus `pfp_immune/src/lib.rs`). All other `32` matched crates had zero missing `.rs` basenames.

| Crate | Files | Bytes | Copied Relative Subpaths (under `code/rust/anomalon/crates_rs/<crate>/`) |
|---|---:|---:|---|
| `omega_contracts` | 1 | 7,699 | `src/omega_contract_binding_audit.rs` |
| `omega_mub` | 26 | 406,964 | `src/bin/mub6_conj2_verifier.rs`, `src/bin/mub6_gap_solver.rs`, `src/bin/mub_continuous_manifold_residue.rs`, `src/bin/mub_deep_run.rs`, `src/bin/mub_dita_seed_cover.rs`, `src/bin/mub_grand_unified_verifier.rs`, `src/bin/mub_haagerup_cover.rs`, `src/bin/mub_karlsson_volume_cover.rs`, `src/bin/mub_quadratic_lift.rs`, `src/bin/mub_szollosi_deltoid_cover.rs`, `src/bin/mub_szollosi_triad_search.rs`, `src/bin/mub_tao_confluence_verifier.rs`, `src/bin/mub_tao_cover.rs`, `src/bin/omega_mub_emit.rs`, `src/bin/omega_mub_verify_all.rs`, `src/omega_native/d6_exact_sos_gram.rs`, `src/omega_native/d6_exact_sos_real.rs`, `src/omega_native/mub6_continuous_chaining/anchor.rs`, `src/omega_native/mub6_continuous_chaining/curve.rs`, `src/omega_native/mub6_degree2_sdp.rs`, `src/omega_native/mub6_degree4_sdp.rs`, `src/omega_native/mub6_degree6_sdp.rs`, `src/omega_native/mub6_degree8_sdp.rs`, `src/omega_native/mub6_deltoid_cusp_asymptotics.rs`, `src/omega_native/mub6_firewall.rs`, `src/omega_native/mub6_matrix_residuals.rs` |
| `omega_operad_canon` | 1 | 952 | `tests/wire_reader.rs` |
| `omega_policy` | 1 | 11,755 | `src/bin/omega_policy_manifest_gate.rs` |
| `omega_quantum_physics` | 1 | 12,455 | `src/exact_entropy.rs` |
| `omega_solvers` | 5 | 56,997 | `src/cert_normal_forms/chase.rs`, `src/cert_normal_forms/finite_dpo.rs`, `src/cert_normal_forms/micnf.rs`, `src/cert_normal_forms/pyrepr.rs`, `src/cert_normal_forms/tsnf.rs` |
| `omega_wdp` | 5 | 95,270 | `src/bin/omega_coda_cli.rs`, `src/bin/omega_dda_gate.rs`, `src/bin/omega_ddc_parse.rs`, `src/bin/omega_operad_mcp.rs`, `src/primitives/omega.rs` |
| `pfp_immune` | 2 | 6,469 | `src/lib.rs`, `tests/wire_reader.rs` |
| `pfp_operads` | 1 | 1,366 | `tests/wire_reader.rs` |
| **Subtotal** | **43** | **599,927** | |

---

## 5. Test Suite Copy Summary (`crates_rs/tests/`)

### 5.1 Full-Copy Test Subdirectories & Manifest (`280` files)

| Subdirectory / File | Category | Files | `.rs` Files | Bytes |
|---|---|---:|---:|---:|
| `crates_rs/tests/Cargo.toml` | `absent_crate_or_shared_test` | 1 | 0 | 488 |
| `crates_rs/tests/adversarial/` | `absent_crate_or_shared_test` | 2 | 2 | 30,194 |
| `crates_rs/tests/alpha_engine/` | `absent_crate_or_shared_test` | 2 | 2 | 12,242 |
| `crates_rs/tests/common/` | `absent_crate_or_shared_test` | 2 | 2 | 6,802 |
| `crates_rs/tests/e2e/` | `absent_crate_or_shared_test` | 1 | 1 | 2,431 |
| `crates_rs/tests/e2e_anomalon_pfp/` | `absent_crate_or_shared_test` | 1 | 1 | 17,461 |
| `crates_rs/tests/fix01_paired_fixtures/` | `absent_crate_or_shared_test` | 2 | 1 | 24,584 |
| `crates_rs/tests/integration/` | `absent_crate_or_shared_test` | 1 | 1 | 4,941 |
| `crates_rs/tests/omega_context_verify/` | `absent_crate_or_shared_test` | 2 | 2 | 13,743 |
| `crates_rs/tests/omega_mcp_client/` | `absent_crate_or_shared_test` | 3 | 3 | 22,084 |
| `crates_rs/tests/omega_prompt_workbench/` | `absent_crate_or_shared_test` | 14 | 10 | 167,011 |
| `crates_rs/tests/omega_search/` | `absent_crate_or_shared_test` | 1 | 1 | 7,737 |
| `crates_rs/tests/omega_symbol_game/` | `absent_crate_or_shared_test` | 54 | 47 | 900,846 |
| `crates_rs/tests/omega_task_harness/` | `absent_crate_or_shared_test` | 1 | 1 | 50,854 |
| `crates_rs/tests/omega_terminalizers/` | `absent_crate_or_shared_test` | 1 | 1 | 4,100 |
| `crates_rs/tests/omega_woland/` | `absent_crate_or_shared_test` | 140 | 83 | 21,206,395 |
| `crates_rs/tests/omega_woland_bench/` | `absent_crate_or_shared_test` | 12 | 12 | 93,227 |
| `crates_rs/tests/probes/` | `absent_crate_or_shared_test` | 4 | 4 | 12,966 |
| `crates_rs/tests/receipts/` | `absent_crate_or_shared_test` | 1 | 1 | 1,868 |
| `crates_rs/tests/omega_engines/` | `matched_but_diverged_snapshot_test` | 8 | 8 | 146,993 |
| `crates_rs/tests/omega_symbol_game_runtime/` | `matched_but_diverged_snapshot_test` | 27 | 24 | 996,753 |
| **Subtotal** | | **280** | **207** | **23,723,720** |

### 5.2 Missing `.rs` Test Files in Matched-Crate Test Subdirectories (`matched_crate_missing_test`)

Across the `37` remaining test subdirectories under `[EXTERNAL_ANOMALON] omega_engine/crates_rs/tests/`, `29` subdirectories had missing `.rs` test basenames (`404` files total), while `8` subdirectories (`omega_combinatorics`, `omega_economics`, `omega_epistemic_immune_system`, `omega_lie_theory`, `omega_majorana`, `omega_operads`, `omega_prompt_civilization`, `omega_sandbox`) had `0` missing `.rs` basenames.

| Test Subdirectory | Copied `.rs` Files | Bytes |
|---|---:|---:|
| `crates_rs/tests/constants/` | 1 | 4,090 |
| `crates_rs/tests/omega_category_theory/` | 3 | 27,072 |
| `crates_rs/tests/omega_certifiers/` | 4 | 52,134 |
| `crates_rs/tests/omega_contracts/` | 23 | 350,327 |
| `crates_rs/tests/omega_finite_probability/` | 5 | 65,690 |
| `crates_rs/tests/omega_functional/` | 4 | 44,024 |
| `crates_rs/tests/omega_fusion_categories/` | 3 | 68,205 |
| `crates_rs/tests/omega_general_relativity/` | 5 | 80,465 |
| `crates_rs/tests/omega_higher_category_theory/` | 19 | 276,838 |
| `crates_rs/tests/omega_holonomy/` | 8 | 126,493 |
| `crates_rs/tests/omega_homology/` | 11 | 172,008 |
| `crates_rs/tests/omega_homotopy_type_theory/` | 1 | 5,503 |
| `crates_rs/tests/omega_kernel/` | 2 | 14,454 |
| `crates_rs/tests/omega_lifts/` | 1 | 3,967 |
| `crates_rs/tests/omega_linear_algebra/` | 8 | 74,235 |
| `crates_rs/tests/omega_local_green_global_red_lggr/` | 10 | 153,329 |
| `crates_rs/tests/omega_measurement/` | 1 | 10,192 |
| `crates_rs/tests/omega_mub/` | 49 | 678,017 |
| `crates_rs/tests/omega_number_theory/` | 8 | 69,176 |
| `crates_rs/tests/omega_operad_theory/` | 5 | 62,562 |
| `crates_rs/tests/omega_pipelines/` | 4 | 74,774 |
| `crates_rs/tests/omega_policy/` | 5 | 50,232 |
| `crates_rs/tests/omega_quantum_physics/` | 75 | 1,207,887 |
| `crates_rs/tests/omega_replay/` | 4 | 37,265 |
| `crates_rs/tests/omega_sheaf_theory/` | 2 | 53,301 |
| `crates_rs/tests/omega_solvers/` | 34 | 741,661 |
| `crates_rs/tests/omega_state/` | 1 | 6,492 |
| `crates_rs/tests/omega_types/` | 6 | 23,521 |
| `crates_rs/tests/omega_wdp/` | 102 | 1,239,769 |
| **Subtotal** | **404** | **5,773,683** |

---

## 6. Swarm3 Pilot Archive (`experiments/anomalon/moscow/woland_v0000/swarm3_pilots/`)

Copied from `[EXTERNAL_ANOMALON] omega_engine_ppo/architecture_review/swarm3/` (originally under `code/rust/anomalon/swarm3_pilots/`, relocated to `experiments/anomalon/moscow/woland_v0000/swarm3_pilots/`) to separate historical Swarm3 pilot artifacts from `crates_rs/` workspace crates while retaining complete Rust coverage.

| Destination Subtree | Contents | Files | `.rs` Files | Bytes |
|---|---|---:|---:|---:|
| `experiments/anomalon/moscow/woland_v0000/swarm3_pilots/der10568_unit_catalogue_pilot/rust/` | `Cargo.toml`, `Cargo.lock`, `src/lib.rs`, `src/bin/catalogue_probe.rs`, `tests/pilot_verification.rs` | 5 | 3 | 44,512 |
| `experiments/anomalon/moscow/woland_v0000/swarm3_pilots/tfq2520_vector_pilot/rust/` | `Cargo.toml`, `Cargo.lock`, `src/lib.rs`, `src/bin/pilot_probe.rs`, `tests/pilot_verification.rs` | 5 | 3 | 37,432 |
| `experiments/anomalon/moscow/woland_v0000/swarm3_pilots/runs/` | `r1A.rs`, `r1B.rs`, `rfinalX1.rs` across 9 run directories | 27 | 27 | 160,476 |
| **Subtotal** | | **37** | **33** | **242,420** |

---

## 7. Verification Summary

- **Exact byte & SHA-256 parity:** Every retained copied file (`1,232` files, `46,861,888` bytes; `alpha_engine`, `omega_quantum_physics`, and `omega_mub` deleted after Wave 1) was hashed with SHA-256 and verified against `inventory.tsv`.
- **1-to-1 bijection:** `inventory.tsv` contains `1,232` data rows matching the exact set of files under `code/rust/anomalon/` excluding `inventory.tsv` and `RUST_COPY_INVENTORY.md`.
- **Workspace isolation:** `code/rust/Cargo.toml` and `code/rust/Cargo.lock` were not modified, and `code/rust/anomalon/` is not registered in the active Cargo workspace.

---

## 8. Claim Hygiene Summary

1. **What this supports:** Every file recorded in `code/rust/anomalon/inventory.tsv` exists on disk under `code/rust/anomalon/` as a byte-identical, SHA-256-checked copy of its declared source path in `C:\Users\a343o\source\repos\anomalon` (commit `5b766e181b8d00f8dcfd88a8e36a2a45ca412497`, superseding Stage-1 baseline `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` after external checkout at `00:43:21Z`), covering the `13` absent crates, `2` diverged runtime snapshot crates, `43` missing `.rs` modules across matched crates, `280` full-copy test suite files, `404` missing-basename `.rs` tests, `4` workspace/root reference files, and `37` Swarm3 pilot Rust files.
2. **What it does not support:** It does not establish that `code/rust/anomalon/` compiles cleanly inside `code/rust/`, that diverged matched crates share identical implementations with `code/rust/`, or that all non-`.rs` test fixtures in the `37` matched-crate test directories were copied.
3. **Narrowest defensible claim:** `code/rust/anomalon/` contains an exact, unbuilt, SHA-256-verified snapshot of `1,232` retained Rust-related files (`46,861,888` bytes) missing or diverged from `code/rust/`, indexed 1-to-1 by `code/rust/anomalon/inventory.tsv`.
4. **Next test needed:** Independent verifier replay of `inventory.tsv` SHA-256 and byte-length checks against `C:\Users\a343o\source\repos\anomalon` and `BASELINE.json`, followed in Phase 2 by targeted Cargo integration and API reconciliation for each crate family before wiring any crate into `code/rust/Cargo.toml`.
