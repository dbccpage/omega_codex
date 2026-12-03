import analysis.mutually_unbiased.mixed_targets.ReductionMergeSound59
import analysis.mutually_unbiased.mixed_targets.ReductionFinalArithmetic

namespace OAI

namespace MUB6.Certificate.MixedTargetSemantics

open MixedSemantics

theorem originalReductionEval (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    Integer.Combination.eval MixedData.targetRows (numericVector B) MixedData.rawCombination =
      (37623398400 : ℝ) * Integer.Sparse.eval originalPolynomial (originalVector B) := by
  rw [← numericReductionEval, reducedMergeEval1917 B hB hF, originalReductionCheck]

end MUB6.Certificate.MixedTargetSemantics

end OAI
