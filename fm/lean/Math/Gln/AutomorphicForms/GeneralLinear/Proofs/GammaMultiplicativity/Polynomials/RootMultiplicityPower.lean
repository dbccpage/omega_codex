import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces

open Polynomial

namespace GeneralLinearForms.Proofs₂.RootMultiplicityPower

theorem main : GeneralLinearForms.GammaMultiplicativity.RootMultiplicityCompMonomial := by
  intro P lam y f hP hl hy hf
  set r : ℂ := lam * y ^ f with hr
  set q : ℂ[X] := C lam * X ^ f with hq
  obtain ⟨R, hPR, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP r
  set m := P.rootMultiplicity r with hm
  have hRe : R.eval r ≠ 0 := fun h => hR (dvd_iff_isRoot.2 h)
  have hqy : q.eval y = r := by simp [hq, hr]
  have hroot : (q - C r).IsRoot y := by simp [IsRoot, hqy]
  obtain ⟨S, hS⟩ := dvd_iff_isRoot.2 hroot
  have hSe : S.eval y ≠ 0 := by
    have h1 := congrArg (fun p => (derivative p).eval y) hS
    simp only [hq, derivative_sub, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
      eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_natCast, eval_zero, eval_one,
      sub_self, zero_mul, mul_zero, add_zero, zero_add, sub_zero, one_mul] at h1
    rw [← h1]
    have : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hf.ne'
    positivity
  have hcomp : P.comp q = (S ^ m * R.comp q) * (X - C y) ^ m := by
    conv_lhs => rw [hPR]
    simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    rw [hS, mul_pow]; ring
  have hev : (S ^ m * R.comp q).eval y ≠ 0 := by
    simp only [eval_mul, eval_pow, eval_comp, hqy]
    exact mul_ne_zero (pow_ne_zero _ hSe) hRe
  have hne : S ^ m * R.comp q ≠ 0 := fun h => hev (by simp [h])
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact mul_ne_zero hne (pow_ne_zero _ (X_sub_C_ne_zero y))
  · rw [hcomp, rootMultiplicity_mul_X_sub_C_pow hne, rootMultiplicity_eq_zero hev, zero_add]

end GeneralLinearForms.Proofs₂.RootMultiplicityPower
