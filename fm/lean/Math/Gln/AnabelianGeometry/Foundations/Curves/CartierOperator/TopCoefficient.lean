import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.IteratedDerivation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
variable (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]
variable (hA : ∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p)
variable (hB : ∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))

include hB in
theorem iterate_dr_char_eq_zero (h : C.F) : (⇑Δ.dr)^[p] h = 0 := by
  obtain ⟨a, rfl, -⟩ := hB Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) h
  rw [iterate_dr_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [iterate_dr_pow_char_mul, t_pow_lt Δ i.2, mul_zero]

theorem deriv_iterate_pred_eq_iterate (h : C.F) : Δ.dr ((⇑Δ.dr)^[p - 1] h) = (⇑Δ.dr)^[p] h := by
  rw [← Function.iterate_succ_apply' (⇑Δ.dr), show (p - 1).succ = p from by
    have := hp.out.one_lt; omega]

include hA hB in
theorem cartier_pow_eq_neg_iterate (h : C.F) : Δ.CartierOperator p h ^ p = -((⇑Δ.dr)^[p - 1] h) := by
  have hex : ∃ h' : C.F, h' ^ p = -((⇑Δ.dr)^[p - 1] h) := by
    obtain ⟨e, he⟩ := (hA (-((⇑Δ.dr)^[p - 1] h))).1 (by
      rw [map_neg, deriv_iterate_pred_eq_iterate, iterate_dr_char_eq_zero Δ p hB, neg_zero])
    exact ⟨e, he.symm⟩
  unfold CoordinateDerivation₂.CartierOperator
  rw [dif_pos hex]
  exact Classical.choose_spec hex

include hA hB in
theorem cartier_eq_of_pow_eq_neg_iterate_deriv {h c : C.F} (hc : c ^ p = -((⇑Δ.dr)^[p - 1] h)) : Δ.CartierOperator p h = c :=
  frobenius_inj C.F p (by
    change Δ.CartierOperator p h ^ p = c ^ p
    rw [cartier_pow_eq_neg_iterate Δ p hA hB, hc])

include hA hB in
theorem forall_cartier_pow_eq_neg_iterate : ∀ h : C.F, Δ.CartierOperator p h ^ p = -((⇑Δ.dr)^[p - 1] h) :=
  cartier_pow_eq_neg_iterate Δ p hA hB

include hA hB in
theorem cartier_add (h h' : C.F) : Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h' := by
  apply cartier_eq_of_pow_eq_neg_iterate_deriv Δ p hA hB
  rw [add_pow_char, cartier_pow_eq_neg_iterate Δ p hA hB, cartier_pow_eq_neg_iterate Δ p hA hB, iterate_dr_add]; ring

include hA hB in
theorem cartier_pow_mul₂ (f h : C.F) : Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h := by
  apply cartier_eq_of_pow_eq_neg_iterate_deriv Δ p hA hB
  rw [mul_pow, cartier_pow_eq_neg_iterate Δ p hA hB, iterate_dr_pow_char_mul]; ring

include hA hB in
theorem cartier_pow_mul_top (a : C.F) : Δ.CartierOperator p (a ^ p * Δ.t₀ ^ (p - 1)) = a := by
  apply cartier_eq_of_pow_eq_neg_iterate_deriv Δ p hA hB
  rw [iterate_dr_pow_char_mul, (iterate_deriv_coordinate_pow Δ (p - 1)).1, wilson_factorial_cast_eq_neg_one]; ring

include hA hB in
theorem cartier_add_semilinear_surjective : (∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h') ∧
    (∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h) ∧ Function.Surjective (Δ.CartierOperator p) :=
  ⟨cartier_add Δ p hA hB, cartier_pow_mul₂ Δ p hA hB,
    fun a => ⟨_, cartier_pow_mul_top Δ p hA hB a⟩⟩

def LastIndexPrime : Fin p := ⟨p - 1, by have := hp.out.one_lt; omega⟩

theorem iterate_dr_pred_char_sum_pow_mul_pow (a : Fin p → C.F) :
    (⇑Δ.dr)^[p - 1] (∑ i, a i ^ p * Δ.t₀ ^ (i : ℕ)) = -(a (LastIndexPrime p) ^ p) := by
  rw [iterate_dr_sum, Finset.sum_eq_single (LastIndexPrime p)]
  · rw [iterate_dr_pow_char_mul]
    change a _ ^ p * (⇑Δ.dr)^[p - 1] (Δ.t₀ ^ (p - 1)) = _
    rw [(iterate_deriv_coordinate_pow Δ (p - 1)).1, wilson_factorial_cast_eq_neg_one]; ring
  · intro i _ hi
    rw [iterate_dr_pow_char_mul, t_pow_lt Δ (show (i : ℕ) < p - 1 by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun h => hi (Fin.ext h)
      omega), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end PadicSections.G.Mv
