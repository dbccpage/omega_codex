import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw
namespace ShortWordSums

theorem univ_fin_two_arrow_fin_two : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0,0], ![0,1], ![1,0], ![1,1]} := by decide

theorem univ_fin_one_arrow_fin_two : (Finset.univ : Finset (Fin 1 → Fin 2)) = {![0], ![1]} := by decide

theorem wsum_two_letters_length_le_two {M : Type} [AddCommMonoid M] (f : List (Fin 2) → M) :
    HasNonzeroRiemannRochSpace.sumOverWordsWeightLe 2 f = f [] + (f [0] + f [1]) + (f [0, 0] + f [0, 1] + f [1, 0] + f [1, 1]) := by
  unfold HasNonzeroRiemannRochSpace.sumOverWordsWeightLe
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, univ_fin_two_arrow_fin_two, univ_fin_one_arrow_fin_two]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [HasNonzeroRiemannRochSpace.wordWeight₂, HasNonzeroRiemannRochSpace.wt, List.ofFn_succ, add_assoc]

end ShortWordSums
end GenusOneDeterminantLaw
end G
end PadicSections
