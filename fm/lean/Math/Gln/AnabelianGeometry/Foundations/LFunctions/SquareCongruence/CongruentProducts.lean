import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def prodOneSubMulX {F : Type} [Field F] (X : Multiset F) : F[X] := (X.map fun x => 1 - C x * Polynomial.X).prod

theorem one_sub_C_mul_X_eq_C_neg_mul_X_add_C {F : Type} [Field F] (x : F) : (1 - C x * Polynomial.X : F[X]) = C (-x) * Polynomial.X + C 1 := by
  simp [map_neg]; ring

theorem natDegree_leadingCoeff_prodOneSubMulX {F : Type} [Field F] (X : Multiset F) (hX : ∀ x ∈ X, x ≠ 0) :
    (prodOneSubMulX X).natDegree = X.card ∧ (prodOneSubMulX X).leadingCoeff = (X.map fun x => -x).prod := by
  unfold prodOneSubMulX
  have hne : ∀ q ∈ X.map (fun x => (1 - C x * Polynomial.X : F[X])), q ≠ 0 := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hq
    rw [one_sub_C_mul_X_eq_C_neg_mul_X_add_C]
    intro h
    have := congrArg (fun p : F[X] => p.coeff 0) h
    simp at this
  constructor
  · rw [Polynomial.natDegree_multiset_prod _ (by
      intro h0; exact hne 0 h0 rfl), Multiset.map_map]
    have : ∀ x ∈ X, ((Polynomial.natDegree ∘ fun x => (1 - C x * Polynomial.X : F[X])) x) = 1 := by
      intro x hx
      simp only [Function.comp_apply]
      rw [one_sub_C_mul_X_eq_C_neg_mul_X_add_C]; exact Polynomial.natDegree_linear (neg_ne_zero.2 (hX x hx))
    rw [Multiset.map_congr rfl this]; simp
  · rw [Polynomial.leadingCoeff_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    simp only [Function.comp_apply]
    rw [one_sub_C_mul_X_eq_C_neg_mul_X_add_C]; exact Polynomial.leadingCoeff_linear (neg_ne_zero.2 (hX x hx))

theorem norm_multiset_prod_eq_one {F : Type} [NormedField F] (X : Multiset F) (hX : ∀ x ∈ X, ‖x‖ = 1) :
    ‖X.prod‖ = 1 := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.prod_cons, norm_mul, hX a (Multiset.mem_cons_self a s),
        ih (fun x hx => hX x (Multiset.mem_cons_of_mem hx)), one_mul]

theorem card_eq_and_prod_close_of_coeff_close {F : Type} [NormedField F] [IsUltrametricDist F] (X Y : Multiset F)
    (hX : ∀ x ∈ X, ‖x‖ = 1) (hY : ∀ y ∈ Y, ‖y‖ = 1) (r : ℝ) (hr : r < 1)
    (h : ∀ k, ‖(prodOneSubMulX X).coeff k - (prodOneSubMulX Y).coeff k‖ ≤ r) :
    X.card = Y.card ∧ ‖X.prod - Y.prod‖ ≤ r := by
  have hX0 : ∀ x ∈ X, x ≠ 0 := fun x hx h0 => by simpa [h0] using hX x hx
  have hY0 : ∀ y ∈ Y, y ≠ 0 := fun y hy h0 => by simpa [h0] using hY y hy
  obtain ⟨dX, lX⟩ := natDegree_leadingCoeff_prodOneSubMulX X hX0
  obtain ⟨dY, lY⟩ := natDegree_leadingCoeff_prodOneSubMulX Y hY0
  have nlX : ‖(prodOneSubMulX X).leadingCoeff‖ = 1 := by
    rw [lX, Multiset.prod_map_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_multiset_prod_eq_one X hX
  have nlY : ‖(prodOneSubMulX Y).leadingCoeff‖ = 1 := by
    rw [lY, Multiset.prod_map_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_multiset_prod_eq_one Y hY
  have hcard : X.card = Y.card := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := h Y.card
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [dX]; exact hlt), zero_sub, norm_neg,
        ← dY] at h1
      rw [Polynomial.coeff_natDegree] at h1
      linarith
    · have h1 := h X.card
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := prodOneSubMulX Y) (by rw [dY]; exact hgt), sub_zero,
        ← dX, Polynomial.coeff_natDegree] at h1
      linarith
  refine ⟨hcard, ?_⟩
  have h1 := h X.card
  have e1 : (prodOneSubMulX X).coeff X.card = (-1) ^ X.card * X.prod := by
    rw [← dX, Polynomial.coeff_natDegree, lX, Multiset.prod_map_neg, dX]
  have e2 : (prodOneSubMulX Y).coeff X.card = (-1) ^ X.card * Y.prod := by
    rw [hcard, ← dY, Polynomial.coeff_natDegree, lY, Multiset.prod_map_neg, dY]
  rw [e1, e2, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h1
  exact h1

end FunctionFieldLFunctionRoots
end G
end PadicSections
