# Consolidated Claim Status Table

> [!NOTE]
> **2026-07-16 path note:** this table is dated. References to the old
> `9999_Q` published path should be resolved against the current
> `general_theory_of_obstruction_calculus/papers/coda_q/` anchor before reuse.

| Claim | Status | Evidence | Notes |
|---|---|---|---|
| Primitive difference has a concrete finite kernel. | SUPPORTED | `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean:13-53` | Requires carrier type. |
| Quotient factorization is governed by invariant congruence. | SUPPORTED | `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean:341-365` | Strong theorem kernel. |
| Finite `Phi/Gamma` trichotomy is implemented. | IMPLEMENTED | `omega_engine/lean4/006_ai_evaluation/006_local_green_global_red_iii_epk_generalized/OmegaCosmology/Primitives/PrimitiveObstructionPipeline.lean:78-138`; `omega_engine/crates/omega_functional/src/trichotomy.rs:14-81` | Current targeted build/test receipts exist. |
| Exact rational evidence is required for exact trichotomy. | IMPLEMENTED | `omega_engine/crates/omega_functional/src/trichotomy.rs:1-5`, `60-81` | Floating results are diagnostic. |
| Authority requires terminalized finite descent plus witness/admissibility. | PARTIALLY_IMPLEMENTED | `omega_engine/crates/omega_types/src/authority.rs:1-33`, `159-193`, `517-540` | Replay soundness remains external. |
| EPK diagnostics do not mint authority. | IMPLEMENTED | `omega_engine/crates/omega_epk/src/ledger.rs:75-88` | Strong local Rust guard. |
| Local green does not imply global correctness. | CONDITIONALLY_SUPPORTED | `omega_engine/research/published/004_local_green_global_red_i_evaluated_path_kernels_for_composed_agent_reliability/004_local_green_global_red_i_evaluated_path_kernels_for_composed_agent_reliability.md:10-20`; `omega_engine/research/published/004_local_green_global_red_i_evaluated_path_kernels_for_composed_agent_reliability/004_local_green_global_red_i_evaluated_path_kernels_claim_ledger.md:26-27` | Needs empirical product validation for broad use. |
| Self-revising systems terminalize under finite-budget hypotheses. | CONDITIONALLY_SUPPORTED | `omega_engine/research/published/003_regime_convergence_in_self_revising_discovery_systems_a_finite_obstruction_calculus_formulation/003_regime_convergence_in_self_revising_discovery_systems_a_finite_obstruction_calculus_formulation.md:103-120` | Not global convergence. |
| The repo implements general self-improvement. | UNSUPPORTED | No end-to-end improvement loop found | Needs A/B experiment. |
| Q statuses are not authority terminals. | SUPPORTED | `omega_engine/lean4/Paper_Q/StatusFirewall.lean:3-13`, `44-70` | Constructor-level separation. |
| Q is an authority-producing layer. | REFUTED | `omega_engine/research/published/9999_Q/v1.0_preprint.md:171-195` | Q is quarantine. |
| Continuum existence creates authority. | REFUTED | `omega_engine/research/published/006_shadows_of_infinity_and_large_language_models/006_shadows_of_infinity_and_large_language_models.md:23-35`, `218-237` | Finite shadows can terminalize; continuum existence alone cannot. |
| QM is derived from Omega. | UNSUPPORTED | `omega_engine/research/published/qm/qm_020_entanglement_as_a_separability_obstruction/qm_020_entanglement_as_a_separability_obstruction_claim_ledger.md`; `omega_engine/research/published/qm/qm_show_the_packet_protocol/qm_show_the_packet_protocol_claim_ledger.md` | Keep as realization spine. |
| Product `Certificate` equals Omega authority. | REFUTED | `omega_engine/crates/omega_sweep_kernel/src/terminalize.rs:19-20` | Rename/fence. |
| Prompt packet hashing is semantic claim decomposition. | UNSUPPORTED | `omega_engine/crates/omega_prompt_packets/src/core.rs:1-8`, `52-80` | It gives stable IDs, not semantics. |
| Business-plan analyzer is productizable. | PARTIALLY_IMPLEMENTED | `omega_engine/crates/omega_business_plan_analyzer/src/lib.rs:1-15` | Needs real sample reports. |
| Meron/FSP general solution is proven. | UNSUPPORTED | FSP prompt says do not claim solved unless terminalized (`omega_engine/research/published/005_the_problem_of_the_fermion_sign/unified_fsp_prompt.md:863-871`) | Finite scaffolds only. |
| Obstruction audit product is feasible now. | CONDITIONALLY_SUPPORTED | Existing packet/terminal/ledger code | Best near-term wedge. |
