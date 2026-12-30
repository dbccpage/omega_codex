import Mathlib

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open Polynomial

variable {CC : Type*} [NormedField CC] [IsUltrametricDist CC] (C' : Subfield CC)

def normLeOneSubring₂ : Subring C' where
  carrier := {a | ‖(a : CC)‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    show ‖((a : CC) * b)‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖((1 : C') : CC)‖ ≤ 1; simp
  add_mem' := fun {a b} ha hb => by
    show ‖((a : CC) + b)‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by show ‖((0 : C') : CC)‖ ≤ 1; simp
  neg_mem' := fun {a} ha => by
    show ‖(-(a : CC))‖ ≤ 1
    rw [norm_neg]; exact ha

def normLtOneIdeal : Ideal (normLeOneSubring₂ C') where
  carrier := {a | ‖((a : C') : CC)‖ < 1}
  add_mem' := fun {a b} ha hb => by
    show ‖(((a : C') : CC) + ((b : C') : CC))‖ < 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by show ‖(((0 : normLeOneSubring₂ C') : C') : CC)‖ < 1; simp
  smul_mem' := fun c a ha => by
    show ‖(((c : C') : CC) * ((a : C') : CC))‖ < 1
    rw [norm_mul]
    have hc : ‖((c : C') : CC)‖ ≤ 1 := c.2
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt ha

theorem norm_of_not_mem (a : normLeOneSubring₂ C') (ha : a ∉ normLtOneIdeal C') : ‖((a : C') : CC)‖ = 1 :=
  le_antisymm a.2 (not_lt.1 ha)

instance instIsMaximalNormLtOneIdeal : (normLtOneIdeal C').IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · have h1 : ‖(((1 : normLeOneSubring₂ C') : C') : CC)‖ < 1 := h
    simp at h1
  · have h1 := norm_of_not_mem C' x hx
    have hx0' : (x : C') ≠ 0 := by
      intro h0
      have : ((x : C') : CC) = 0 := by rw [h0]; rfl
      rw [this, norm_zero] at h1; exact zero_ne_one h1
    let y : normLeOneSubring₂ C' := ⟨(x : C')⁻¹, by
      show ‖(((x : C')⁻¹ : C') : CC)‖ ≤ 1
      rw [Subfield.coe_inv, norm_inv, h1, inv_one]⟩
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0')
    rw [← hyx]; exact J.mul_mem_left y hxJ

theorem infinite_quotient_normLtOneIdeal [IsAlgClosed C'] : Infinite (normLeOneSubring₂ C' ⧸ normLtOneIdeal C') := by
  letI := Ideal.Quotient.field (normLtOneIdeal C')
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  letI := Fintype.ofFinite (normLeOneSubring₂ C' ⧸ normLtOneIdeal C')
  set N := Fintype.card (normLeOneSubring₂ C' ⧸ normLtOneIdeal C')
  have hN : 1 < N := Fintype.one_lt_card
  have hdeg1 : degree (1 - X : C'[X]) < N := by
    refine (degree_sub_le _ _).trans_lt ?_
    rw [degree_one, degree_X]
    have : ((1 : ℕ) : WithBot ℕ) < (N : WithBot ℕ) := by exact_mod_cast hN
    exact max_lt (lt_of_le_of_lt (by exact_mod_cast Nat.zero_le 1) this) this
  have hfd : (X ^ N + (1 - X) : C'[X]).degree ≠ 0 := by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact_mod_cast (show N ≠ 0 by omega)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hfd
  have ht' : t ^ N + (1 - t) = 0 := by simpa using ht
  have e : (t : CC) ^ N = (t : CC) - 1 := by
    have := congrArg (fun s : C' => (s : CC)) ht'
    push_cast at this
    linear_combination this
  have htn : ‖(t : CC)‖ ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have h1 : ‖(t : CC) - 1‖ ≤ ‖(t : CC)‖ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg, norm_one]; exact max_le le_rfl hgt.le
    have h2 : ‖(t : CC)‖ < ‖(t : CC)‖ ^ N := by
      calc ‖(t : CC)‖ = ‖(t : CC)‖ ^ 1 := (pow_one _).symm
        _ < _ := pow_lt_pow_right₀ hgt (by omega)
    rw [← e, norm_pow] at h1
    linarith
  let tO : normLeOneSubring₂ C' := ⟨t, htn⟩
  have e0 : tO ^ N + (1 - tO) = 0 := by
    apply Subtype.ext; push_cast; exact ht'
  have hk := FiniteField.pow_card (Ideal.Quotient.mk (normLtOneIdeal C') tO)
  have := congrArg (Ideal.Quotient.mk (normLtOneIdeal C')) e0
  rw [map_add, map_pow, map_sub, map_one, map_zero, hk] at this
  simp at this

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
