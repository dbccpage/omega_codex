import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WordExpansion.WeightedSumEmptyWord

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

theorem sumOverWordsWeightLe_cons {d : ℕ} {M : Type} [AddCommMonoid M] (k : ℕ) (i : Fin d)
    (F : List (Fin d) → M) :
    sumOverWordsWeightLe k (fun w => match w with
      | [] => 0
      | j :: w' => if j = i then F w' else 0) =
    if wt i ≤ k then sumOverWordsWeightLe (k - wt i) F else 0 := by
  unfold sumOverWordsWeightLe
  rw [Finset.sum_range_succ']
  simp only [List.ofFn_zero, ite_self, Finset.sum_const_zero, add_zero]
  have hstep : ∀ n ∈ Finset.range k, (∑ w : Fin (n + 1) → Fin d,
      if wordWeight₂ (List.ofFn w) ≤ k then (match List.ofFn w with
        | [] => 0
        | j :: w' => if j = i then F w' else 0) else 0) =
      ∑ w : Fin n → Fin d, if wt i + wordWeight₂ (List.ofFn w) ≤ k then F (List.ofFn w) else 0 := by
    intro n _
    rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      wtw_cons₂]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [Finset.sum_congr rfl hstep]
  split_ifs with hk
  · have hr := sumOverWordsWeightLe_eq_sum_range (k - wt i) k (by have := one_le_letterWeight i; omega) F
    unfold sumOverWordsWeightLe at hr
    rw [hr]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro w _
    have : (wt i + wordWeight₂ (List.ofFn w) ≤ k) ↔ (wordWeight₂ (List.ofFn w) ≤ k - wt i) := by omega
    simp only [this]
  · apply Finset.sum_eq_zero
    intro n _
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]; omega

end HasNonzeroRiemannRochSpace
end G
end PadicSections
