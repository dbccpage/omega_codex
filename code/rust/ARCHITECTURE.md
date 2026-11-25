# Golden Rust Workspace Architecture (`code/rust`)

**Status:** Active target architecture (Slice 3 — `L4 sciences/` & `L5 protocol/` Consolidation)
**AuthorityEffect:** None. Human specification and clean-architecture taxonomy; operational enforcement lives in `Cargo.toml`, compiler/Clippy lints, and compiled Rust tests (`code/rust/src/checks/` and `code/rust/src/governance/`).

---

## 1. Purpose

`omega_codex/code/rust` is the single canonical Rust workspace consolidating all Omega Codex, Anomalon (`omega_engine/crates_rs`), Proposal Fidelity Protocol (`proposal_fidelity_protocol_pfp/code/rust`), and legacy TFQM (`theory_of_finite_quantum_mechanics/code/rust`) Rust estates without duplicate twin crates or mechanical prefix clones.

---

## 2. Eight-Layer Clean Architecture & Inward Dependency Rule

Dependencies MUST point **strictly inward**: `L8 -> L7 -> L6 -> L5 -> L4 -> L3 -> L2 -> L1 -> L0`.
No crate in layer $L_k$ may depend on any crate in layer $L_j$ with $j > k$.

**L0/L1 Boundary Clarification:** `L0` (`src/core/`) crates have zero dependencies on `L2–L8` (and `engine_contracts` MUST NOT depend on `engine_replay`, `engine_state`, or `L2–L8`). Strictly acyclic edges from `L0` to pure `L1` math kernels (`linear_algebra`, `engine_functional`, `engine_category_theory`) that carry zero dependency back onto `L0` governance crates are permitted where schemas or replay/types embed exact algebraic types.

| Layer | Folder / Scope | Canonical Crates | Responsibility |
|---|---|---|---|
| **L0** | `src/core/` | `constants`, `engine_kernel`, `engine_types`, `engine_wire_primitives`, `engine_policy`, `engine_contracts`, `engine_certifiers`, `engine_measurement`, `engine_replay`, `omega_codex_kernels`, `omega_ooutwire_primitives` | Pure value objects, exact rational/cyclotomic/interval scalars, canonical JSON serialization (JCS), receipt envelopes, policy & contract schemas, append logs, 19L57G1 core primitives. Zero dependencies on layers L2–L8 (strictly acyclic L1 math-kernel edges only). |
| **L1** | `src/*` (Math) | `linear_algebra`, `algebraic_fields`, `engine_number_theory`, `engine_combinatorics`, `engine_category_theory`, `engine_higher_category_theory`, `engine_homotopy_type_theory`, `engine_fusion_categories`, `engine_functional`, `engine_lie_theory`, `engine_operad_theory`, `engine_homology`, `engine_sheaf_theory`, `engine_holonomy`, `engine_finite_probability`, `engine_solvers` | Exact matrix/polynomial/field algebra, homological & categorical structures, optimization/projection solvers. |
| **L2** | `src/*` (Physics & WDP) | `engine_quantum_physics`, `omega_qed`, `omega_general_relativity`, `omega_mub`, `engine_majorana`, `engine_wdp`, `lggr_derivations`, `lggr_evaluation` (unified with `epk`) | Finite QM, MUB6 covers, QED, discrete GR, Majorana, WDP/LGGR/EPK engines. |
| **L3** | `src/*` (Derivations) | `tfqm_genesis_tm`, `tfqm_gleason_checks`, `tfqm_chsh_norm_admission`, `tfqm_classical_action_wave`, `tfqm_fsp`, `tfqm_ravera_dfm`, `tfqm_three_role_gate`, `tfqm_variety_fisher`, `tfqm_variety_graph`, `least_action_replay`, `tfqm_auth_incompleteness`, `tfqm_tensor_composition`, `inquiry-boundary`, `perception-divergence`, `code_manipulation` | Omega Codex derivation-specific witnesses and replay crates bound to DAG derivation nodes. |
| **L4** | `src/sciences/` | `omega_biology`, `omega_chemistry`, `omega_economics`, `omega_machine_learning` | Domain sciences imported from Anomalon without duplicate copies. |
| **L5** | `src/protocol/` | `omega_intelligence`, `omega_sandbox`, `omega_operad_canon`, `omega_operads`, `omega_epistemic_immune_system`, `omega_prompt_civilization` (unified with `prompt_evolution`), `pfp_immune`, `pfp_operads`, `omega_obstruction_transfer` (`pfp_runtime` is superseded by canonical L6 `engine_symbol_host_runtime` using canonical L0 `src/core/contracts/corpus/contracts_pfp/` and `src/core/contracts/build_support/contract_shapes_build.rs`; PFP `pfp_runtime` test/alias reconciliation plus `pfp` & `core_adversary` -> `omega_woland` are deferred to L6 / Slice 4) | Protocol, operadic composition, epistemic immune, and isolation-seam crates deduplicated across Anomalon, PFP, and OC. |
| **L6** | `src/runtime/` | `omega_engines`, `omega_symbol_game`, `engine_symbol_host_runtime` (single canonical Symbol Game / PFP runtime unifying Anomalon `omega_symbol_game_runtime` and PFP `pfp_runtime`), `omega_woland` (unifying Anomalon `omega_woland` & PFP `core_adversary`), `omega_woland_bench`, `pfp`, `auto_p`, `omega_autop_s1`, `omega_autop_s2`, `omega_atpu_c5*`, `omega_atpu`, `engine_lifts`, `engine_pipelines`, `engine_runtime`, `engine_state`, `omega_search`, `omega_prompt_workbench`, `omega_mcp_client`, `alpha_engine`, `omega_task_harness`, `omega_id_run`, `omega_terminalizers`, `omega_wdp_action_host` | Execution runtimes, swarm orchestration, hardware/formal pipelines, Symbol Game host runtime. |
| **L7** | `src/tools/` | `governance`, `pfp_cli`, `pfp_native_sidecar_host`, `energy_slope_harness`, `first_things_review`, `der117_bridge`, `omega_language_census`, `omega_context_verify` | CLI tools, sidecar hosts, governance contract/score checker, and review harnesses. |
| **L8** | `src/checks/` & `tests/` | `checks_g01`–`checks_g10`, `codex_check_common`, `normal_forms`, `e2e_campaign`, consolidated `tests/` | Repository-wide DAG, Lean, receipt, and regression verifiers. |

---

## 3. Deduplication & Naming Policy

1. **One canonical crate per domain:** Twin crates differing only by `engine_*` / `omega_*` / `core_*` prefixes and mechanical `// Origin:` / `// Claim: urn:...` stamps are merged once into the single canonical crate in `code/rust`.
2. **Strip mechanical rebranding on import:** Rewrite internal `omega_*` / `core_*` crate imports to the canonical `omega_codex` package names, preserve pure LF (`\n`), and remove stale external `// Origin: omega_engine/...` or `// Origin: engine/...` comments rather than preserving artificial forks.
3. **Transition aliases only in `[workspace.dependencies]`:** When importing downstream crates that reference `omega_*` or `core_*` package names, map aliases cleanly in `code/rust/Cargo.toml` (`omega_kernel = { package = "engine_kernel", path = "src/core/kernel" }`) rather than duplicating crates or breaking downstream callers.
4. **Clean tests & hygiene:** Centralized governance records live outside `code/rust/` under `governance/rust/records/` (managed via `governance/rust/make_contract.py` and `code/rust/Makefile`), keeping `code/rust/` free of `.contract.score.yaml` / `.doc.yaml` sidecars.

---

## 4. Receipt & DAG Pin Policy

Several paths under `code/rust/` are pinned by live executable verifiers and committed cryptographic receipts:
- `operations/cicd/gates.toml` (`rust_build`, `autop_s1`, `autop_s2`, `autop_s3`, `atpu_s4`, `atpu_s4_firmware`, `lggr_rust`, `cw_*`, `tfqm_ravera_dfm`)
- `dag/derivations/integration/verification/rust_kernels_verification.json` (`code/rust/Cargo.toml`, `Cargo.lock`, `src/core/omega_codex_kernels/Cargo.toml`, `src/lib.rs`, `tests/{unit,integration,e2e,mutation}/...`)
- `dag/derivations/integration/dita_torus_replay/replay.omega-mub.json` (`Cargo.lock`, `src/core/kernel/src/interval.rs`, `src/mub/...`, `src/number_theory/...`, `tests/mub/test_dita_torus_replay.rs`)
- `dag/derivation_dag.json` and `dag/tripartite_correspondence_audit.json`
- `code/rust/src/checks/checks_g01`–`checks_g10`

Existing pinned crate paths keep their current locations while new layers (`src/sciences/`, `src/protocol/`, expanded `src/core/` and `src/runtime/`) land cleanly, and hash-bound files such as `src/core/kernel/src/interval.rs` remain untouched. Whenever `code/rust/Cargo.lock` or any receipt-bound input changes, all affected receipts (`rust_kernels_verification.json`, `replay.omega-mub.json`, and `dag/derivations/FILE_RECEIPTS.tsv`) are re-executed and updated together.

---

## 5. Consolidation Roadmap

Full machine-readable inventory and twin diffs live in `governance/rust/manifests/golden_rust_audit.json` and `governance/rust/manifests/golden_rust_audit.md`.

1. **Slice 1 (merged):** `ARCHITECTURE.md` + `L0 core/` unification (`engine_kernel`, `engine_types`, `engine_policy`, `engine_replay`, `engine_certifiers`, `engine_contracts`) + `omega_ooutwire_primitives` import from PFP.
2. **Slice 2 (merged, #532):** `L1 math/` & `L2 physics/` unification — deferred `engine_types` exact-rational diagnostics (`diagnostic_vector`, `xi_diagnostic`, `dual_witness`) paired with `engine_functional` (`ast_dependency_complex`, `regime_obstruction`, `quantum_gaps`, `xi`, `norms`, `phi1`), `engine_solvers` (`cert_claim_terms_gate`, `cert_cohomology_c011`, `cert_reasoning_gates`, `router_swarm_learning_client`, `solver_f2_cubic_fibre_peel`), `lggr_evaluation` (`witnesses`), and `engine_wdp` (`action_observation`, `institution`, `institution_ic`, `mutation_suite`, `observation_cost::parse_canonical_rational`, `bin/obl04_correspondence`, and `omega_ooutwire_primitives` dependency).
3. **Slice 3 (current):** `L4 src/sciences/` (`omega_biology`, `omega_chemistry`, `omega_economics`, `omega_machine_learning`) & `L5 src/protocol/` (`omega_intelligence`, `omega_sandbox`, `omega_operad_canon`, `omega_operads`, `omega_epistemic_immune_system`, `omega_prompt_civilization` unified with `src/runtime/prompt_evolution`, `pfp_immune`, `pfp_operads`, `omega_obstruction_transfer`). PFP `pfp_runtime` (alongside its `contracts_pfp`/`contract_shapes_build.rs` duplicates) is superseded by canonical L6 `engine_symbol_host_runtime` (`src/runtime/symbol_host_runtime`) and canonical L0 `src/core/contracts/`, with PFP `pfp_runtime` test/alias reconciliation, `pfp` (which depends on L6 `omega_engines`/`engine_pipelines`), and PFP `core_adversary` (a 95-file twin of L6 `omega_woland`, which depends on L6 `engine_symbol_host_runtime`) deferred to Slice 4 to preserve strict inward dependencies and avoid duplicate twin crates.
4. **Slice 4 (next):** `L6 src/runtime/` & `L7 src/tools/` (`omega_engines`, `omega_woland` unifying PFP `core_adversary`'s `000a750b0` operad-canon delta, `pfp` + `pfp_runtime` test/alias reconciliation against `engine_symbol_host_runtime`, `omega_symbol_game`, `omega_search`, `omega_prompt_workbench`, `omega_mcp_client`, `alpha_engine`, `omega_*` harnesses, `pfp_cli`, `pfp_native_sidecar_host`; note `auto_p` under `src/autop/auto_p` and `omega_atpu` under `src/atpu/omega_atpu` already landed on `main` in PR `#543`).
5. **Slice 5:** Orphan / standalone workspace cleanup (`tests/` deduplication, remaining unique TFQM MUB/six_module/l4a_six artifacts), `code/rust` clippy/unwrap hardening, and coordinated DAG/receipt updates.
