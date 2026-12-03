import analysis.mutually_unbiased.pair_targets.Partition15
import analysis.mutually_unbiased.pair_targets.IntegerTerms

namespace OAI

namespace MUB6.Certificate.PairTargetSemantics

theorem weightedTerm15 {H : CMatrix} (hH : IsHadamard H) :
    (47029248 : ℝ) * weightedAverage H term15 =
      Integer.Sparse.eval integerTerm15 (PairSemantics.momentVector H) := by
  unfold weightedAverage
  rw [partition15 hH]
  norm_num [term15, integerTerm15, monomialValue15, Sparse.eval, Integer.Sparse.eval]
  all_goals ring

end MUB6.Certificate.PairTargetSemantics

end OAI
