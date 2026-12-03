import analysis.mutually_unbiased.pair_targets.Partition23
import analysis.mutually_unbiased.pair_targets.IntegerTerms

namespace OAI

namespace MUB6.Certificate.PairTargetSemantics

theorem weightedTerm23 {H : CMatrix} (hH : IsHadamard H) :
    (47029248 : ℝ) * weightedAverage H term23 =
      Integer.Sparse.eval integerTerm23 (PairSemantics.momentVector H) := by
  unfold weightedAverage
  rw [partition23 hH]
  norm_num [term23, integerTerm23, monomialValue23, Sparse.eval, Integer.Sparse.eval]
  all_goals ring

end MUB6.Certificate.PairTargetSemantics

end OAI
