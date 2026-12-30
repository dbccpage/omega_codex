import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.CoefficientDerivation

noncomputable section

open Polynomial

namespace PadicSections.G.Mv

variable {R : Type} [Field R] (D : Derivation ℤ R R) (u : R)

theorem twistedIteratePoly_coeff_of_lt (n : ℕ) : ∀ k, n < k → (TwistedIteratePoly D u n).coeff k = 0 := by
  induction n with
  | zero => intro k hk; simp [TwistedIteratePoly, coeff_one]; omega
  | succ n ih =>
    intro k hk
    rw [twistedIteratePoly_succ, coeff_add, coeff_coeffDerivation₂, ih k (by omega), map_zero, zero_add]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [mul_assoc, coeff_C_mul, coeff_X_mul, ih j (by omega), mul_zero]

theorem twistedIteratePoly_coeff_self (n : ℕ) : (TwistedIteratePoly D u n).coeff n = u ^ n := by
  induction n with
  | zero => simp [TwistedIteratePoly]
  | succ n ih =>
    rw [twistedIteratePoly_succ, coeff_add, coeff_coeffDerivation₂, twistedIteratePoly_coeff_of_lt D u n (n + 1) (by omega),
      map_zero, zero_add, mul_assoc, coeff_C_mul, coeff_X_mul, ih, pow_succ, mul_comm]

theorem twistedIteratePoly_coeff_zero (n : ℕ) (hn : 1 ≤ n) : (TwistedIteratePoly D u n).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp [twistedIteratePoly_succ, coeff_coeffDerivation₂, TwistedIteratePoly]
  | succ m ih =>
    rw [twistedIteratePoly_succ, coeff_add, coeff_coeffDerivation₂, ih (by omega), map_zero, zero_add,
      mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]

def TwistedIterateOne (n : ℕ) : R := (TwistedIteratePoly D u n).eval 1

theorem eval_one_coeffDerivation (g : R[X]) : (CoeffDerivation₂ D g).eval 1 = D (g.eval 1) := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, eval_add, eval_add, hf, hg, map_add]
  | monomial n a =>
    have : CoeffDerivation₂ D (monomial n a) = monomial n (D a) := by
      ext k; rw [coeff_coeffDerivation₂, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [this, eval_monomial, eval_monomial, one_pow, mul_one, mul_one]

theorem twistedIterateOne_zero : TwistedIterateOne D u 0 = 1 := by simp [TwistedIterateOne, TwistedIteratePoly]

theorem twistedIterateOne_succ (n : ℕ) :
    TwistedIterateOne D u (n + 1) = D (TwistedIterateOne D u n) + u * TwistedIterateOne D u n := by
  simp only [TwistedIterateOne, twistedIteratePoly_succ, eval_add, eval_one_coeffDerivation, eval_mul, eval_C, eval_X,
    mul_one]

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

theorem derivative_p :
    derivative (TwistedIteratePoly D u p) = C ((⇑D)^[p - 1] u) := by
  rw [derivative_Y]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [hq, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [TwistedIteratePoly]
  · intro m hm
    have hm' := Finset.mem_range.1 hm
    have : ((((q + 1).choose (m + 1) : ℕ) : R[X])) = 0 := by
      rw [← C_eq_natCast, C_eq_zero, CharP.cast_eq_zero_iff R p, ← hq]
      exact hp.out.dvd_choose_self (by omega) (by omega)
    rw [this, zero_mul]

theorem twistedIterateOne_p : TwistedIterateOne D u p = u ^ p + (⇑D)^[p - 1] u := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hder := derivative_p D u p
  have hc : ∀ k ∈ Finset.range (p + 1), (TwistedIteratePoly D u p).coeff k * 1 ^ k =
      (if k = p then u ^ p else 0) + (if k = 1 then (⇑D)^[p - 1] u else 0) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [one_pow, mul_one]
    rcases Nat.lt_or_ge k 1 with h0 | h1
    · have : k = 0 := by omega
      subst this
      rw [twistedIteratePoly_coeff_zero D u p (by omega), if_neg (by omega), if_neg (by omega), add_zero]
    rcases Nat.lt_or_ge k p with hlt | hge
    · have e := congrArg (fun f => f.coeff (k - 1)) hder
      simp only [coeff_derivative, coeff_C] at e
      rw [show k - 1 + 1 = k by omega] at e
      rw [if_neg (by omega), zero_add]
      by_cases hk1 : k = 1
      · subst hk1; simp at e; rw [if_pos rfl, e]
      · rw [if_neg hk1]
        rw [if_neg (by omega)] at e
        have hne : ((k - 1 : ℕ) : R) + 1 ≠ 0 := by
          rw [show ((k - 1 : ℕ) : R) + 1 = ((k : ℕ) : R) by
            rw [show k = (k - 1) + 1 by omega]; push_cast; simp]
          rw [Ne, CharP.cast_eq_zero_iff R p]
          intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        exact (mul_eq_zero.1 e).resolve_right hne
    · have : k = p := by omega
      subst this
      rw [twistedIteratePoly_coeff_self, if_pos rfl, if_neg (by omega), add_zero]
  unfold TwistedIterateOne
  have hdeg : (TwistedIteratePoly D u p).natDegree < p + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact twistedIteratePoly_coeff_of_lt D u p k (by exact_mod_cast hk)
  rw [eval_eq_sum_range' hdeg, Finset.sum_congr rfl hc, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (by simp), if_pos (by simp; omega)]

end PadicSections.G.Mv
