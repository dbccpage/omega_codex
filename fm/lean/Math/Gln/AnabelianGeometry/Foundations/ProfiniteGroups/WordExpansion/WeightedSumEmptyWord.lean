import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

theorem one_le_letterWeight {d : ℕ} (i : Fin d) : 1 ≤ wt i := by
  unfold wt; split_ifs <;> omega

theorem wtw_cons₂ {d : ℕ} (i : Fin d) (w : List (Fin d)) : wordWeight₂ (i :: w) = wt i + wordWeight₂ w := by
  simp [wordWeight₂]

theorem length_le_wordWeight {d : ℕ} (w : List (Fin d)) : w.length ≤ wordWeight₂ w := by
  induction w with
  | nil => simp [wordWeight₂]
  | cons i w ih => rw [wtw_cons₂]; have := one_le_letterWeight i; simp; omega

theorem sumOverWordsWeightLe_eq_sum_range {d : ℕ} {M : Type} [AddCommMonoid M] (k N : ℕ) (hN : k + 1 ≤ N)
    (f : List (Fin d) → M) :
    sumOverWordsWeightLe k f = ∑ n ∈ Finset.range N, ∑ w : Fin n → Fin d,
      if wordWeight₂ (List.ofFn w) ≤ k then f (List.ofFn w) else 0 := by
  unfold sumOverWordsWeightLe
  apply Finset.sum_subset
  · intro n hn; simp at hn ⊢; omega
  · intro n _ hn
    simp at hn
    apply Finset.sum_eq_zero
    intro w _
    have := length_le_wordWeight (List.ofFn w)
    simp at this
    rw [if_neg]; omega

theorem sumOverWordsWeightLe_ite_nil {d : ℕ} {M : Type} [AddCommMonoid M] (k : ℕ) (a : M) :
    sumOverWordsWeightLe k (fun w : List (Fin d) => if w = [] then a else 0) = a := by
  unfold sumOverWordsWeightLe
  rw [Finset.sum_range_succ']
  have h1 : ∀ n ∈ Finset.range k, (∑ w : Fin (n + 1) → Fin d,
      if wordWeight₂ (List.ofFn w) ≤ k then (if List.ofFn w = [] then a else 0) else 0) = 0 := by
    intro n _
    apply Finset.sum_eq_zero
    intro w _
    have : List.ofFn w ≠ [] := by simp
    simp [this]
  rw [Finset.sum_eq_zero h1, zero_add]
  simp [wordWeight₂]

end HasNonzeroRiemannRochSpace
end G
end PadicSections
