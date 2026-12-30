import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.NewtonIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CyclicColumnMatrices
open ArtinAllFields.EisensteinLadder

variable {R : Type} [CommRing R]

theorem map_newton' {R' : Type} [CommRing R'] (f : R →+* R') (N : ℕ) (a : ℕ → R) (k : ℕ) :
    f (newton N a k) = newton N (fun i => f (a i)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [newton]
    · rw [newton, newton]
      simp only [map_sub, map_neg, map_mul, map_add, map_natCast, map_one, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih _ (Nat.succ_lt_succ i.2)]

theorem newton_eq_trace {N : ℕ} (y : Matrix (Fin N) (Fin N) R) (k : ℕ) :
    newton N y.charpolyRev.coeff k = (y ^ k).trace := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [newton]
    · have h0 : y.charpolyRev.coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; exact Matrix.eval_charpolyRev
      rw [newton, neg_mul, newton_step, neg_neg, Finset.sum_range_succ' , h0, one_mul,
        Fin.sum_univ_eq_sum_range (fun i => y.charpolyRev.coeff (k - i) * newton N y.charpolyRev.coeff (i + 1)),
        ← Finset.sum_range_reflect (fun i => y.charpolyRev.coeff (k - i) * newton N y.charpolyRev.coeff (i + 1))]
      simp only [Nat.sub_zero]
      rw [sub_eq_iff_eq_add, add_comm, add_right_inj]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show k - (k - 1 - i) = i + 1 by omega, show k - 1 - i + 1 = k - (i + 1) + 1 by omega,
        ih _ (by omega)]

theorem newton_inj [IsDomain R] [CharZero R] {N : ℕ} {a b : ℕ → R} (h0 : a 0 = b 0)
    (h : ∀ k, newton N a k = newton N b k) : a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact h0
    · have e := h (k + 1)
      rw [newton, newton, Finset.sum_congr rfl (g := fun i : Fin k => b (k - i) * newton N b (i + 1))
        fun i _ => by rw [ih _ (by omega), h]] at e
      have : ((k : R) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      exact mul_left_cancel₀ this (by linear_combination -e)

end ArtinAllFieldsProofs.CyclicColumnMatrices
