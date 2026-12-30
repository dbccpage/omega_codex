import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]

theorem finrank_eq_two_of_card_eq_sq (hq : Fintype.card F = p ^ 2) : Module.finrank (ZMod p) F = 2 := by
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  rw [hq, ZMod.card] at h
  exact (Nat.pow_right_injective hp.out.two_le h).symm

theorem algebraMap_trace_eq_add_pow (hq : Fintype.card F = p ^ 2) (a : F) :
    algebraMap (ZMod p) F (Algebra.trace (ZMod p) F a) = a + a ^ p := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_eq_two_of_card_eq_sq hq, Nat.card_zmod]
  simp [Finset.sum_range_succ]

theorem frobenius_trace_pow_char_of_card_eq_sq (hq : Fintype.card F = p ^ 2) (a : F) :
    Algebra.trace (ZMod p) F (a ^ p) = Algebra.trace (ZMod p) F a := by
  apply (algebraMap (ZMod p) F).injective
  rw [algebraMap_trace_eq_add_pow hq, algebraMap_trace_eq_add_pow hq, ← pow_mul, ← pow_two]
  have : a ^ (p ^ 2) = a := by rw [← hq]; exact FiniteField.pow_card a
  rw [this, add_comm]

theorem exists_trace_ne_zero_of_card_eq_sq (hq : Fintype.card F = p ^ 2) : ∃ a : F, Algebra.trace (ZMod p) F a ≠ 0 := by
  by_contra h
  push Not at h
  have hp2 := hp.out.two_le
  have hev : ∀ a : F, (X ^ p + X : F[X]).eval a = 0 := by
    intro a
    have := algebraMap_trace_eq_add_pow hq a
    rw [h a, map_zero] at this
    simp [this.symm, add_comm]
  have hdeg : (X ^ p + X : F[X]).natDegree = p := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp <;> omega
  have hlt : (X ^ p + X : F[X]).natDegree < Fintype.card F := by
    rw [hdeg, hq]; nlinarith
  have h0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (X ^ p + X : F[X])
    Function.injective_id hev hlt
  have := congrArg (fun f => f.coeff 1) h0
  have hp1 : p ≠ 1 := by omega
  simp [coeff_X, coeff_X_pow] at this
  rw [if_neg (Ne.symm hp1)] at this
  simp at this

end G
end PadicSections
