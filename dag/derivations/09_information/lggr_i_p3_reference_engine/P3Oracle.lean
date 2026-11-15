import WitnessedDifference.LggrIFiveTrace
import WitnessedDifference.LggrIKernelComposition
import WitnessedDifference.LggrIEvaluatorResidual
import WitnessedDifference.LggrIFullResidual
import WitnessedDifference.LggrICancellation
import WitnessedDifference.LggrIMetricDefinitions
import WitnessedDifference.LggrICountGap
import WitnessedDifference.LggrILocalDashboard
import WitnessedDifference.EvaluatorGluingDefect
import WitnessedDifference.ProductOfExperts
import WitnessedDifference.LggrINgdExposure
import WitnessedDifference.LggrIGlobalFailure
import WitnessedDifference.ExpertAggregation

#check WitnessedDifference.LggrIFiveTrace.B2_exact_rates
#print axioms WitnessedDifference.LggrIFiveTrace.B2_exact_rates
#check WitnessedDifference.LggrIKernelComposition.C1_evaluated_kernel_composition
#print axioms WitnessedDifference.LggrIKernelComposition.C1_evaluated_kernel_composition
#check WitnessedDifference.LggrIEvaluatorResidual.D2_weighted_residual_over_carrier
#print axioms WitnessedDifference.LggrIEvaluatorResidual.D2_weighted_residual_over_carrier
#check WitnessedDifference.LggrIFullResidual.pointwise_four_term
#print axioms WitnessedDifference.LggrIFullResidual.pointwise_four_term
#check WitnessedDifference.LggrICancellation.D4_cancellation_not_pointwise_zero
#print axioms WitnessedDifference.LggrICancellation.D4_cancellation_not_pointwise_zero
#check WitnessedDifference.LggrIMetricDefinitions.E1_ngd_pgd_zdr_partition
#print axioms WitnessedDifference.LggrIMetricDefinitions.E1_ngd_pgd_zdr_partition
#check WitnessedDifference.LggrIMetricDefinitions.E1_rate_definitions
#print axioms WitnessedDifference.LggrIMetricDefinitions.E1_rate_definitions
#check WitnessedDifference.LggrICountGap.E2_count_gap_eq_delta_sum
#print axioms WitnessedDifference.LggrICountGap.E2_count_gap_eq_delta_sum
#check WitnessedDifference.LggrILocalDashboard.E3_local_pass_count_does_not_determine_global
#print axioms WitnessedDifference.LggrILocalDashboard.E3_local_pass_count_does_not_determine_global
#check WitnessedDifference.EvaluatorGluingDefect.dashboard_rates_countermodel
#print axioms WitnessedDifference.EvaluatorGluingDefect.dashboard_rates_countermodel
#check WitnessedDifference.EvaluatorGluingDefect.sumDelta_eq_pgd_minus_ngd
#print axioms WitnessedDifference.EvaluatorGluingDefect.sumDelta_eq_pgd_minus_ngd
#check WitnessedDifference.EvaluatorGluingDefect.egd_eq_ngd_add_pgd
#print axioms WitnessedDifference.EvaluatorGluingDefect.egd_eq_ngd_add_pgd
#check WitnessedDifference.ProductOfExperts.normalized_total
#print axioms WitnessedDifference.ProductOfExperts.normalized_total
#check WitnessedDifference.ProductOfExperts.normalized_hard_veto
#print axioms WitnessedDifference.ProductOfExperts.normalized_hard_veto
#check WitnessedDifference.ProductOfExperts.disjoint_support_refused
#print axioms WitnessedDifference.ProductOfExperts.disjoint_support_refused
#check WitnessedDifference.LggrINgdExposure.E11_ngd_bounded_by_local_pass_count
#print axioms WitnessedDifference.LggrINgdExposure.E11_ngd_bounded_by_local_pass_count
#check WitnessedDifference.LggrIGlobalFailure.E18_global_failure_decomposition
#print axioms WitnessedDifference.LggrIGlobalFailure.E18_global_failure_decomposition
#check WitnessedDifference.LggrIGlobalFailure.source_guarded_strict_gap
#print axioms WitnessedDifference.LggrIGlobalFailure.source_guarded_strict_gap
#check WitnessedDifference.ExpertAggregation.hard_iff_all
#print axioms WitnessedDifference.ExpertAggregation.hard_iff_all
#check WitnessedDifference.ExpertAggregation.hard_accept_implies_vote
#print axioms WitnessedDifference.ExpertAggregation.hard_accept_implies_vote
#check WitnessedDifference.ExpertAggregation.score_scaled
#print axioms WitnessedDifference.ExpertAggregation.score_scaled

open WitnessedDifference.EvaluatorGluingDefect
private def samples (n index : Nat) : List EvalTriple :=
  (List.range n).map fun i =>
    let w := index / 8^(n-1-i) % 8
    ⟨w/4 % 2 == 1, w/2 % 2 == 1, w % 2 == 1⟩
def main : IO Unit := do
  for n in List.range 5 do
    if n > 0 then
      for i in List.range (8^n) do
        let ts := samples n i
        IO.println s!"P3,{n},{i},{ts.length},{cnt loc ts},{cnt gpass ts},{sumDelta ts},{cnt ngd ts},{cnt pgd ts},{cnt zdr ts},{egd ts},{cnt gfail ts},{cnt lrgr ts}"
