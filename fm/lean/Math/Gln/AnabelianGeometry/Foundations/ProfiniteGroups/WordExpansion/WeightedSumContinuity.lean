import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WordExpansion.WeightedSumCons
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WordExpansion.InvariantFunctionConstant
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WordExpansion.DifferenceOperator

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

theorem sumOverWordsWeightLe_sub {d : ℕ} {M : Type} [AddCommGroup M] (k : ℕ) (f f' : List (Fin d) → M) :
    sumOverWordsWeightLe k f - sumOverWordsWeightLe k f' = sumOverWordsWeightLe k (fun w => f w - f' w) := by
  unfold sumOverWordsWeightLe
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro n _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro w _
  split_ifs <;> simp

theorem continuous_sumOverWordsWeightLe (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] {d : ℕ}
    (fi : List (Fin d) → F → ℤ_[l]) (hc : ∀ w, Continuous (fi w))
    {M : Type} [AddCommGroup M] [Module ℤ_[l] M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℤ_[l] M] (k : ℕ) (c : List (Fin d) → M) :
    Continuous (fun g => sumOverWordsWeightLe k (fun w => fi w g • c w)) := by
  unfold sumOverWordsWeightLe
  refine continuous_finset_sum _ (fun n _ => continuous_finset_sum _ (fun w _ => ?_))
  split_ifs
  · exact (hc _).smul continuous_const
  · exact continuous_const

end HasNonzeroRiemannRochSpace
end G
end PadicSections
