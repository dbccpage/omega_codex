import Gln.ForMathlib.Field.Automorphism.Complex
import Gln.ForMathlib.LinearAlgebra.Spectrum.Eigenvalue

namespace Matrix

open Polynomial

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {f : Matrix ι ι K}

theorem isNilpotent_of_trace_pow_eq_zero (zero : ∀ n : ℕ, (f ^ (n + 1)).trace = 0) :
    IsNilpotent f := by
  obtain ⟨k, q, not_dvd, split⟩ : ∃ (k : ℕ) (q : K[X]), ¬X ∣ q ∧ minpoly K f = X ^ k * q :=
    WfDvdMonoid.max_power_factor (minpoly.ne_zero_of_finite K f) irreducible_X
  obtain ⟨a, b, bezout⟩ : IsCoprime (X ^ (k + 1)) q :=
    (irreducible_X.coprime_iff_not_dvd.2 not_dvd).pow_left
  have congruent {r s : K[X]} (t) (eq : r = s + t * (X ^ k * q)) : aeval f r = aeval f s := by
    simp [eq, ← split]
  let e := a * X ^ (k + 1)
  have idempotent : IsIdempotentElem (aeval f e) :=
    (_root_.map_mul ..).symm.trans (congruent (-(a * b * X)) (by linear_combination e * bezout))
  have trace_eq : (aeval f e).trace = 0 := by
    simp [e, aeval_eq_sum_range (p := a), Finset.sum_mul, ← pow_add, ← add_assoc, zero]
  have vanishes : aeval f e = 0 := toLinAlgEquiv'.map_eq_zero_iff.1 <|
    LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (idempotent.map toLinAlgEquiv')
      ((trace_toLin'_eq _).trans trace_eq)
  have power : aeval f (X ^ k) = aeval f (X ^ k * e) :=
    congruent b (by linear_combination -X ^ k * bezout)
  exact ⟨k, by rwa [_root_.map_mul, vanishes, mul_zero, aeval_X_pow] at power⟩

end Matrix

namespace Matrix

open Polynomial

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsReduced R] {M : Matrix ι ι R}

theorem charpoly_eq_X_pow_of_isNilpotent (hM : IsNilpotent M) :
    M.charpoly = X ^ Fintype.card ι := by
  have nilpotent := Polynomial.isNilpotent_iff.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent hM)
  refine sub_eq_zero.1 ?_
  ext i
  exact (nilpotent i).eq_zero

theorem det_one_add_of_isNilpotent (hM : IsNilpotent M) : (1 + M).det = 1 := by
  simpa [eval_charpoly] using congr(eval 1 $(charpoly_eq_X_pow_of_isNilpotent hM.neg))

theorem pow_eq_zero_of_isNilpotent_of_card_le (hM : IsNilpotent M) {k : ℕ}
    (le : Fintype.card ι ≤ k) :
    M ^ k = 0 :=
  pow_eq_zero_of_le le (by simpa [charpoly_eq_X_pow_of_isNilpotent hM] using M.aeval_self_charpoly)

end Matrix
