# LGGR I Lean claim map

The [evaluated path kernels](../lean4/LGGR/EvaluatedPathKernels.lean),
[contingency tables](../lean4/LGGR/Contingency.lean) and
[numbered claims](../lean4/LGGR/NumberedClaims.lean) are available through
`import LGGR.NumberedClaims`. See the [corpus guide](../lean4/README.md)
for the current build and axiom audit. The [historical declaration audit](https://github.com/dbccpage/omega_codex/blob/f946fb1043/atlas/ANA-090-LGGR/docs/lean_axioms.txt)
covers the original Volume I source.

The kernels sum integer contributions with multiplicity. Counts become
rates only with a positive denominator. Real exponential weights and
differentiation remain outside these proofs.

Status meanings:

- **MECHANIZED:** the named Lean declaration formally mechanizes the finite paper claim.
- **MECHANIZED-PARTIAL:** Lean formally mechanizes an algebraic or discrete specialization,
  while part of the displayed prose claim remains outside Lean.
- **PROSE:** no Lean theorem is claimed.
- **N/A:** executable or publication fact, not a Lean proposition.

## Root declarations

| Ledger ID | Root declaration | Status | Scope |
|---|---|---|---|
| B1 | B1_local_green_global_red_witness | MECHANIZED | explicit Boolean counterexample |
| B2 | B2_phone_identity; B2b–B2e | MECHANIZED | exact five-trace integer counts |
| B3 | — | PROSE | classical finite modeling scope |
| B4 | — | PROSE | real weighted-kernel definition |
| C1 | C1_kernel_composition_under_G1_G2_G3; C1b; C1c; C1d | MECHANIZED-PARTIAL | finite integer sums over supplied lists; no real exponential |
| C2 | C1c_g1_set_isomorphism | MECHANIZED-PARTIAL | G1 is an explicit equivalence between global paths and the dependent disjoint union of compatible pairs; G2–G3 remain supplied hypotheses |
| D1 | D1_delta_trichotomy | MECHANIZED | Boolean defect range |
| D2 | D2_defect_corrected_kernel_identity, corrected_matrix_kernel | MECHANIZED-PARTIAL | additivity, then a matrix term under weight factorization on supplied Cartesian rows |
| D3 | D3_fully_corrected_kernel_identity | MECHANIZED-PARTIAL | abstract additive two-channel expansion |
| D4 | D4_cancellation_not_pointwise_zero | MECHANIZED | finite signed cancellation witness |
| E1 | E1_ngd_pgd_zdr_partition | MECHANIZED | class-count partition |
| E2 | E2_count_gap_eq_delta_sum | MECHANIZED | count identity |
| E3 | E3_local_pass_count_does_not_determine_global | MECHANIZED | explicit indistinguishable local summaries |
| E4 | E4_local_dashboard_does_not_carry_global_or_delta | MECHANIZED | quotient non-factorization |
| E5 | E5_defect_class_semantic_normal_forms | MECHANIZED | Boolean normal forms |
| E6 | E6_egd_zero_iff_all_zdr | MECHANIZED | zero absolute defect iff all ZDR |
| E7 | E7_egd_decomposition | MECHANIZED | EGD and ZDR partition |
| E8 | E8_signed_defect_balance | MECHANIZED | signed count balance |
| E9 | E9_pass_rates_do_not_determine_egd, sample_contingency, ngd_feasible_iff, sharp_defect_endpoints, egd_parity | MECHANIZED | equal margins can hide cancellation. EGD has the parity of their sum |
| E10 | E10_defect_moment_reconstruction | MECHANIZED | oriented count reconstruction |
| E11 | E11_ngd_bounded_by_local_pass_count | MECHANIZED | exposure bound |
| E12 | E12_diagnostic_dashboard_factors | MECHANIZED | defect packet factors through diagnostic quotient |
| E13 | E13_defect_packet_non_sufficiency, nonzero_defect_determines_verdicts | MECHANIZED | only zero merges two verdict pairs |
| E14 | E14_defect_packet_plus_local_determines_global | MECHANIZED | one-bit reconstruction; dual in the same file |
| E15 | E15_defect_packet_eq_iff_defect_kind_eq | MECHANIZED | kind is packet normal form |
| E16 | E16_bool_dashboard_cannot_be_exact, every_diagnostic_pair, every_defect_kind | MECHANIZED | four diagnostic classes, three defect kinds. Three witnesses already rule out a Boolean key |
| E17 | E17_carrier_collision_induces_zero_relation | MECHANIZED | carrier collision |
| E18 | E18_global_failure_decomposition | MECHANIZED | failure partition |
| F1 | — | PROSE | empirical hypothesis |
| F2 | activation_derivative_formula; activation_first_order_condition | MECHANIZED-PARTIAL | integer algebraic shadow, not real differentiation |
| F3 | SingleCrossing; sign_positive_before_single_crossing; sign_negative_after_single_crossing | MECHANIZED-PARTIAL | implication from an assumed integer sign pattern |
| F4–F5 | — | PROSE | expert-model algebra and interpretation |
| P1–P4 | — | PROSE | empirical program, implementation, and scope; P1–P4 are distinct from structural hypotheses G1–G4 |
| P5 | P5_proposal_weighted_composition_under_G1_G2_G3_G4 | MECHANIZED-PARTIAL | integer factorization theorem |
| P6 | — | PROSE | related-work positioning |
| H1 | false_red_two_record_counts; cancellation_sample_zero_delta_but_positive_egd | MECHANIZED-PARTIAL | selected finite collapse examples; no adequacy certificate |
| H2a | H2_structural_guard_implies_ngd_strictly_below_global_failure | MECHANIZED | the supplied joint rejection suffices, as shown by ngd_strict_gap_iff_joint_rejection |
| H2b | H2b_one_minus_gpr_eq_ngd_add_lrgr | MECHANIZED | global-failure count partition |
| H2c | always_local_pass_counts | MECHANIZED | count specialization when all local products pass |
| H3–H6 | — | PROSE | publication and modeling boundaries |
| H7 | — | N/A | summary of this map and a current build receipt |
| I1 | I1_verdict_ceiling | MECHANIZED | target mixed on a carrier fiber cannot factor |
| I2 | witness_fabrication_indistinguishable | MECHANIZED | equal carrier inputs give equal induced verdicts |
| I3 | I3_local_product_invariant | MECHANIZED | local-product fiber invariance |
| I4 | I4_green_mixed_forces_negative_defect | MECHANIZED | mixed green fiber yields NGD |
| I5 | I5_green_mixed_strict_pass_gap | MECHANIZED | finite two-record gap |
| I6 | I6_no_downstream_refinement | MECHANIZED | equality preserved by post-composition |
| I7a | I7a_diagnostic_pair_factors_when_Eg_invariant | MECHANIZED | the diagnostic pair factors under global-evaluator invariance |
| I7b | I7b_Eg_no_factor_through_packet_quotient_of_mixed | MECHANIZED | the global evaluator alone cannot factor across a mixed fiber |

## Limits and counterexamples

* `g1_allows_duplicate_enumeration` repeats a boundary even though the
  one-path model satisfies both G1 inverse laws. `kernel_on_matching_corpus`
  requires a permutation to move the generated sum to another list.
* `single_crossing_need_not_vanish` gives an integer sign pattern with a
  nonzero value at the crossing. Neither side condition fixes that value.
* The named integer examples in `OmegaCore` give arithmetic consequences of
  supplied numbers. `no_diagonal_only_decoder` varies the free increment
  while fixing both weights. This proves a failure of recovery in that
  input model. No physics or organizational authority follows.
