import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientInduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace LaurentCoefficientShift

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem shift (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) :
    ∀ (m : ℤ) (j : ℤ) (f : C.F), C.cf V t (j + m) (t ^ (-m) * f) = C.cf V t j f := by
  have t0 : t ≠ 0 := Cv.ne_zero_of_isUnif₁₀ V ht
  intro m
  induction m using Int.induction_on with
  | zero => intro j f; simp
  | succ m ih =>
    intro j f
    have e : t ^ (-((m : ℤ) + 1)) * f = t⁻¹ * (t ^ (-(m : ℤ)) * f) := by
      rw [neg_add, zpow_add₀ t0, zpow_neg_one]; ring
    have h2 := Cv.laurentCoeff_uniformizer_mul hc ht (t⁻¹ * (t ^ (-(m : ℤ)) * f)) (j + m)
    rw [← mul_assoc, mul_inv_cancel₀ t0, one_mul] at h2
    rw [e, show j + ((m : ℤ) + 1) = j + m + 1 by ring, ← h2, ih]
  | pred m ih =>
    intro j f
    have e : t ^ (-(-(m : ℤ) - 1)) * f = t * (t ^ (-(-(m : ℤ))) * f) := by
      rw [show -(-(m : ℤ) - 1) = -(-(m : ℤ)) + 1 by ring, zpow_add₀ t0, zpow_one]; ring
    rw [e, Cv.laurentCoeff_uniformizer_mul hc ht, show j + (-(m : ℤ) - 1) + 1 = j + -(m : ℤ) by ring, ih]

theorem laurentCoeff_zero₂ (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ) :
    C.cf V t j 0 = 0 := by
  have h := ((hc V t ht).2.2.1 0 (j - 1)).1 (by simp)
  exact h j (by omega)

theorem laurentCoeff_smul₂ (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ) (b : Ω) (f : C.F) :
    C.cf V t j (algebraMap Ω C.F b * f) = b * C.cf V t j f := by
  have h := (hc V t ht).2.1 j b f 0
  rw [add_zero, laurentCoeff_zero₂ hc ht, add_zero, Algebra.smul_def] at h
  exact h

theorem laurentCoeff_sub₃ (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ) (f g : C.F) :
    C.cf V t j (f - g) = C.cf V t j f - C.cf V t j g := by
  have h := (hc V t ht).2.1 j (-1) g f
  rw [neg_one_smul, neg_add_eq_sub] at h
  rw [h]; ring

theorem laurentCoeff_uniformizer_zpow_neg (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (m j : ℤ) :
    C.cf V t j (t ^ (-m)) = if j = m then 1 else 0 := by
  have h := shift hc ht m (j - m) 1
  rw [mul_one, sub_add_cancel] at h
  rw [h, ← map_one (algebraMap Ω C.F), Cv.laurentCoeff_algebraMap hc ht]
  by_cases hj : j = m
  · simp [hj]
  · rw [if_neg (by omega), if_neg hj]

end LaurentCoefficientShift

end PadicSections.G.Mv
