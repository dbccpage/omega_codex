# Lean 4 Claim Map: Theory of Finite Quantum Mechanics

Bidirectional mapping between monograph claim ledger IDs (`[TFQM-NN]`) and Lean 4 formal declarations across the standalone package kernel (`lean4/finite_qm_core/FiniteQM.lean`, Lean 4.35.0 core) and connected repository modules (`fm/lean/`, `experiments/rsabreak/lean4/`, sibling `004_sign_problem_fermions/lean4/`, `005_majorana/lean4/`).

## Standalone Package Kernel (`lean4/finite_qm_core/FiniteQM/`)

| Claim ID | `FQ-*` Node | Lean 4 Declaration (`lean4/finite_qm_core/FiniteQM/`) | Kind / Status | Axiom Dependency |
| :--- | :--- | :--- | :--- | :--- |
| `TFQM-55` | `FQ-RIVAL` | `seven_readings` | Mechanized Theorem | None (Lean 4.35.0 core `decide`) |
| `TFQM-55` | `FQ-RIVAL` | `mixer_permutes_triple` | Mechanized Theorem | `propext`, `Classical.choice`, `Quot.sound` (Lean 4.35.0 core `grind`) |
| `TFQM-55` | `FQ-RIVAL` | `quarter_permutes_triple` | Mechanized Theorem | `propext`, `Classical.choice`, `Quot.sound` (Lean 4.35.0 core `grind`) |
| `TFQM-55` | `FQ-SELECTOR`, `FQ-I3-DEBT` | `selectorPaper`, `i3DebtFence`, `mixerHypothesis`, `quarterHypothesis`, `i3LawHypothesis` | Conditional / Scope-Fence Marker | None (marker only; paper route open) |
| `TFQM-56` | `FQ-CHANNEL-ISO` | `column_sums_do_not_resolve_identity` | Mechanized Theorem | None (Lean 4.35.0 core `decide`) |
| `TFQM-56` | `FQ-POP-TABLE` | `population_table_is_not_an_amplitude_test` | Mechanized Theorem | None (Lean 4.35.0 core `decide`) |
| `TFQM-56` | `FQ-FIREWALL` | `structure_does_not_mint_authority` | Mechanized Theorem | None (definitional `rfl`) |
| `TFQM-56` | `FQ-INERT` | `inertMarkFence` | Scope-Fence Marker | None (marker only) |
| `TFQM-09`, `TFQM-10` | `FQ-L1`, `FQ-BORN-VALUE` | `l1_total_is_sum_of_born_values`, `born_value_reencoding_3_4` | Mechanized Theorem | `propext`, `Classical.choice`, `Quot.sound`, `l1_total_is_sum_of_born_values._native.native_decide.ax_1_1` (`l1_total_is_sum_of_born_values` via `native_decide`); None (`born_value_reencoding_3_4` via `decide`) |
| `TFQM-11` | `FQ-SUP`, `FQ-INT` | `phase_invisible_to_born`, `interference_not_l1` | Mechanized Theorem | None (`rfl` / `decide`) |
| `TFQM-11` | population fiber of R | `rotation_population_split` | Mechanized Theorem | None (`decide`). Integer populations only. The split-surjective descent criterion stays in `fm/lean/Math/WitnessedDifference/Descent.lean`. |
| `TFQM-20` | `FQ-MERMIN` | `no_noncontextual_assignment` | Mechanized Theorem | None (case split + `rfl`) |
| `TFQM-22`, `TFQM-28` | `FQ-ENT`, `FQ-PATH`, `FQ-CPTP` | `product_factors_and_bell_does_not`, `path_sum_step_eq_kernel`, `population_shadow_columns` | Mechanized Theorem | None (`decide` / `rfl`) |

### Everett and slit witnesses (`FiniteQM/EverettAndSlit.lean`, edition 1.2.0)

Local kernel only. Monorepo names such as DER-24425 and DER-24440 are citations. They are not re-implemented in this file. Phase-fiber and Lamperti names that appear in repository imports stay outside this table.

| Claim ID | Declaration in `EverettAndSlit.lean` | Status | Axiom dependency (`#print axioms`, 2026-12-09) |
| :--- | :--- | :--- | :--- |
| `TFQM-68` | `zsqrt2_conj_add` | Mechanized Theorem | `propext` |
| `TFQM-68` | `zsqrt2_conj_mul` | Mechanized Theorem | `propext` |
| `TFQM-68` | `zsqrt2_conj_fixes_rational` | Mechanized Theorem | `propext` |
| `TFQM-68` | `dw_countermodel_norm_sum` | Mechanized Theorem | None |
| `TFQM-70` | `slit_visibility_duality_polynomial` | Mechanized Theorem | `propext` |
| `TFQM-70` | `slit_pythagorean_9_1_10` | Mechanized Theorem | None |
| `TFQM-71` | `slit_noisy_attenuation_gap` | Mechanized Theorem | None |
| `TFQM-73` | `eraser_marginals_sum_flat` | Mechanized Theorem | `propext`, `Quot.sound` |
| `TFQM-74` | `coherent_reversal_restores_offdiag` | Mechanized Theorem | None |

## Connected Repository Lean 4 Modules (`fm/lean/` and Frontier Modules)

| Claim ID | Lean 4 Module & Representative Declarations | Scope / Status | Axiom Dependency (per module headers / receipts) |
| :--- | :--- | :--- | :--- |
| `TFQM-04` | `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`, `fm/lean/Aleph/0.0.2.1.0.PrimitiveDifference.lean` | Mechanized (with `Classical.choice` in abstract `history_report_criterion`; constructive in `PregenConstructive`) | `{propext, Quot.sound, Classical.choice}` |
| `TFQM-05`–`TFQM-06` | `fm/lean/Math/Analysis/L1ReplicaScale.lean`, `fm/lean/Math/Imported/L1ObstructionFramework/LpGeneralCertificate.lean` | Mechanized (finite cases & lower bound) | `{propext, Quot.sound}` |
| `TFQM-07`–`TFQM-08` | `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean` (`k23_uncentered_zero_duality_gap`), `fm/lean/Math/QuantumInfo/TraceNormCptpMonotone.lean` (`traceNorm_of_cptp_monotone`) | Mechanized ($K_{2,3}$ two-eigenvalue integer case; full $M_n(\mathbb{C})$ Kraus-channel CPTP trace-norm monotonicity) | `{propext, Quot.sound}` (`DerivationDagQMClosure`); `{propext, Classical.choice, Quot.sound}` (`TraceNormCptpMonotone`) |
| `TFQM-14`–`TFQM-19` | `fm/lean/Sciences/Physics/Quantum/FiniteQM.lean`, `fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`, `fm/lean/Sciences/Physics/Quantum/GleasonBornCompletion.lean` | Mechanized (finite context, Sorkin, Busch, rational countermodels, uniform completion) | `{propext, Quot.sound, Classical.choice}` (for continuum/completion modules) |
| `TFQM-30`–`TFQM-32` | `fm/lean/Math/Analysis/ClassicalActionWave.lean`, `fm/lean/Math/PhaseKernels/ClassicalBranchResidual.lean`, `fm/lean/Math/Tfqm/VarietyFisher.lean` | Mechanized (1D/3D differential-ring identities & Leibnizian graph iff) | `{propext, Quot.sound}` |
| `TFQM-49`–`TFQM-51` | `experiments/rsabreak/lean4/ContainerlessFactoringKernel.lean`, `005_majorana/lean4/MajoranaReadoutObstructions.lean`, `004_sign_problem_fermions/lean4/ContainerlessSignPushforward.lean` | Mechanized (51 public theorems compiled live 2026-12-04) | `{propext, Quot.sound}` |
| `TFQM-57` | `fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean` (`separable_sylvester_iff_psd`, `quarter_turn_iff_isotropic`, `no_finite_pair_list_forces_square`, `cyclic_c4_forces_isotropic`, `orbitDecomp_spec`, `general_h2_uniqueness`, `separable_iff_axis_sum`) | Mechanized (Core Lean 4.33; 79 theorems) | `{propext, Quot.sound}` |
| `TFQM-58` | `fm/lean/Sciences/Physics/Quantum/JordanQubit/SupportedJordanCatalogue.lean` (`classicalEntry`, `qubitEntry`, `supported_entry_calibrated`, `complexQubit_supported`, `spinQubit_supported`, `extension_agrees`) | Mechanized (Mathlib Classical) | `{propext, Classical.choice, Quot.sound}` |
| `TFQM-59` | `fm/lean/Sciences/Physics/Quantum/AnyonRibbonRacahGauge.lean` (`racah_level3_fibonacci_f_matrix_not_euclidean_orthonormal`, `racah_level3_fibonacci_f_matrix_weighted_metric_unitarity`, `su2_level_quantum_dimensions_not_su3_casimirs_fence`, `su2_weight_lattice_rank1_not_su3_rank2_color_fusion_fence`, `tfq0044_su2_level_scope_ledger_fence`) | Mechanized (Mathlib) | `{propext, Classical.choice, Quot.sound}` |
| `TFQM-60` | `fm/lean/Sciences/Physics/Quantum/DiscreteDynamicsStone.lean` (`no_bool_half_step`, `sqrt_toggle_scaled_squares`, `interpolant_not_unique`, `cayley_norm_identity`, `stone_discrete_generator_ambiguity`, `stone_continuum_interface_priced`) | Mechanized (Core Lean 4) | `{propext, Quot.sound}` |
| `TFQM-61` | `fm/lean/Sciences/Physics/Relativity/{CosmologicalCouplingReplay,FieldEquationConstraintReplay}.lean` (`rust_cosmological_action_unit_test_replay`, `anisotropic_curvature_vanishing_scalar_mean_fence`, `regge_edge_residual_zero_iff`, `dewitt_kinetic_null_and_negative_modes`, `two_hinge_curvature_grad_cancellation_fence`), `code/rust/sciences/physics/relativity/null_cone_replay/lean/8_proofs.lean` (`60` total `theorem` declarations, `18` main declarations axiom-audited in `verification/lean-axioms.txt`) | Mechanized (Mathlib for Relativity replays; Core Lean 4.33 for `8_proofs.lean`) | `{propext, Classical.choice, Quot.sound}` (`Relativity`); `{propext, Quot.sound}` (`8_proofs.lean`) |
