import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.ComplexesToMatrices

open Polynomial in
theorem isNilpotent_of_trace_pow {L : Type} [Field L] [CharZero L] {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n L) (h : ∀ k : ℕ, 1 ≤ k → Matrix.trace (A ^ k) = 0) : IsNilpotent A := by
  classical
  set p : L[X] := X * A.charpoly with hpdef
  have hp0 : p ≠ 0 := mul_ne_zero X_ne_zero A.charpoly_monic.ne_zero
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  set j := rootMultiplicity 0 p with hjdef
  have hj : 1 ≤ j := (rootMultiplicity_pos hp0).mpr (by simp [p])
  simp only [map_zero, sub_zero] at hpq hq
  have hcop : IsCoprime ((X : L[X]) ^ j) q :=
    ((irreducible_X.coprime_iff_not_dvd).mpr hq).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  have hpA : aeval A p = 0 := by simp [p, Matrix.aeval_self_charpoly]
  have hAq : A ^ j * aeval A q = 0 := by
    rw [hpq, map_mul, map_pow, aeval_X] at hpA; exact hpA
  set e : Matrix n n L := aeval A (a * X ^ j) with hedef
  have key : (a * X ^ j) * (a * X ^ j) = a * X ^ j - (a * b) * (X ^ j * q) := by
    linear_combination (a * X ^ j) * hab
  have hXq : aeval A ((X : L[X]) ^ j * q) = 0 := by rw [map_mul, map_pow, aeval_X, hAq]
  have he : IsIdempotentElem e := by
    show e * e = e
    rw [hedef, ← map_mul, key, map_sub, map_mul (aeval A) (a * b), hXq, mul_zero, sub_zero]
  have htr : Matrix.trace e = 0 := by
    rw [hedef, aeval_eq_sum_range, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.trace_smul]
    rcases i with _ | i
    · rw [coeff_mul_X_pow', if_neg (by omega), zero_smul]
    · rw [h (i + 1) (by omega), smul_zero]
  have he0 : e = 0 := by
    have hf : IsIdempotentElem (Matrix.toLin' e) := by
      show Matrix.toLin' e * Matrix.toLin' e = Matrix.toLin' e
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, he.eq]
    have := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hf).mp (by rw [Matrix.trace_toLin'_eq]; exact htr)
    exact Matrix.toLin'.injective (by rw [this, map_zero])
  refine ⟨j, ?_⟩
  have key2 : (X : L[X]) ^ j = X ^ j * (a * X ^ j) + b * (X ^ j * q) := by
    linear_combination (-(X : L[X]) ^ j) * hab
  have := congrArg (aeval A) key2
  rw [map_add, map_mul (aeval A) ((X : L[X]) ^ j) (a * X ^ j), map_mul (aeval A) b, hXq, ← hedef, he0] at this
  simpa using this

end ArtinAllFieldsProofs.ComplexesToMatrices
