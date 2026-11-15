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

-- Reuse existing proofs; this executable view does not assert real exp/pow facts.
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
open WitnessedDifference.EvaluatorGluingDefect
private def trace (a b g : Bool) : EvalTriple := ⟨a,b,g⟩
private def a : List EvalTriple := [trace true true true,trace true true true,trace true true false,trace true true false,trace true true false,trace true true false,trace true false false,trace false true false,trace false false false,trace false false false]
private def b : List EvalTriple := [trace true true true,trace true true false,trace true true false,trace true true false,trace true true false,trace true true false,trace true false true,trace false true false,trace false false false,trace false false false]
private def row (name : String) (ts : List EvalTriple) : IO Unit :=
  IO.println s!"P2,{name},{ts.length},{cnt loc ts},{cnt gpass ts},{sumDelta ts},{cnt ngd ts},{cnt pgd ts},{cnt zdr ts},{egd ts}"
def main : IO Unit := do
  row "phone" WitnessedDifference.LggrIFiveTrace.fixture
  row "system_a" a
  row "system_b" b
  row "cancellation" [trace true true false,trace false true true]
  row "clean" [trace true true true]
  row "lggr" [trace true true false]
  for x in [false,true] do
    for y in [false,true] do
      for z in [false,true] do
        row s!"bool_{b2n x}{b2n y}{b2n z}" [trace x y z]
