import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Conjugates
open Polynomial

theorem exists_isUnit_mul_eq {n K : Type} [Fintype n] [DecidableEq n] [Field K] (x : Matrix n n K) :
    ∃ y, IsUnit y ∧ ∀ e, Commute x e → Commute y e ∧ ∀ z, z * x * e = e → y * e = x * e := by
  obtain ⟨q, factor, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ x.charpoly_monic.ne_zero 0
  generalize x.charpoly.rootMultiplicity 0 = k at factor
  rw [map_zero, sub_zero] at factor hq
  have zero : x ^ k * aeval x q = 0 := by simpa [factor] using x.aeval_self_charpoly
  have coprime : IsCoprime X q := irreducible_X.coprime_iff_not_dvd.2 hq
  obtain ⟨a, b, bezout⟩ : IsCoprime (X + q) (X ^ k * q) :=
    .mul_right (.pow_right (by simpa using coprime.symm.mul_add_left_left 1))
      (by simpa using coprime.add_mul_left_left 1)
  refine ⟨x + aeval x q, .of_mul_eq_one_right (aeval x a) (by simpa [zero] using congrArg (aeval x) bezout),
    fun e he => ?_⟩
  have commute : Commute e (aeval x q) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton K x) he.symm
  refine ⟨he.add_left commute.symm, fun z hz => ?_⟩
  have power (j : ℕ) : z ^ j * e * x ^ j = e := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [mul_assoc, he.eq] at hz
      rwa [pow_succ, pow_succ', ← mul_assoc, mul_assoc _ e x, mul_assoc _ z, hz]
  rw [add_mul, add_eq_left, ← commute.eq, ← power k, mul_assoc, zero, mul_zero]

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Conjugates
