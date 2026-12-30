import Gln.ForMathlib.Compatibility02.Lemmas

open Complex

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

noncomputable def leviFormRe (φ : E → F) (z : E) : E →L[ℝ] E →L[ℝ] F :=
  (4⁻¹ : ℝ) • (fderiv ℝ (fderiv ℝ φ) z +
    (fderiv ℝ (fderiv ℝ φ) z).bilinearComp (I • .id ℝ E) (I • .id ℝ E))

theorem leviFormRe_apply {φ : E → ℝ} {z : E} (v w : E) : leviFormRe φ z v w =
    (fderiv ℝ (fderiv ℝ φ) z v w + fderiv ℝ (fderiv ℝ φ) z (I • v) (I • w)) / 4 := by
  simp [leviFormRe, div_eq_inv_mul, mul_add]

noncomputable def leviFormDiag (φ : E → F) (z v : E) : F := leviFormRe φ z v v

end SeveralVariables
