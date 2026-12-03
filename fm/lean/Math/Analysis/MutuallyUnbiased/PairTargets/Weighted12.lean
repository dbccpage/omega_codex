import analysis.mutually_unbiased.pair_targets.Partition12
import analysis.mutually_unbiased.pair_targets.IntegerTerms

namespace OAI

namespace MUB6.Certificate.PairTargetSemantics

theorem weightedTerm12 {H : CMatrix} (hH : IsHadamard H) :
    (47029248 : ℝ) * weightedAverage H term12 =
      Integer.Sparse.eval integerTerm12 (PairSemantics.momentVector H) := by
  unfold weightedAverage
  rw [partition12 hH]
  norm_num [term12, integerTerm12, monomialValue12, Sparse.eval, Integer.Sparse.eval]
  all_goals ring

end MUB6.Certificate.PairTargetSemantics

end OAI
