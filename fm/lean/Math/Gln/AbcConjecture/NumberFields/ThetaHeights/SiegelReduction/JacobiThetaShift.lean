module
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Complex

theorem tsum_exp_shift_eq {t : ℂ} (ht : 0 < t.im) (α : ℝ) (w : ℂ) :
    ∑' n : ℤ, cexp (Real.pi * I * t * ((n : ℂ) + α) ^ 2 + 2 * Real.pi * I * ((n : ℂ) + α) * w) =
      (-I * t) ^ (-(1 / 2 : ℂ)) * ∑' m : ℤ, cexp (-Real.pi * I * ((m : ℂ) - w) ^ 2 / t + 2 * Real.pi * I * m * α) := by
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have hL : ∀ n : ℤ, cexp (Real.pi * I * t * ((n : ℂ) + α) ^ 2 + 2 * Real.pi * I * ((n : ℂ) + α) * w) =
      cexp (Real.pi * I * t * α ^ 2 + 2 * Real.pi * I * α * w) * jacobiTheta₂_term n (t * α + w) t := by
    intro n
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    ring
  have hR : ∀ m : ℤ, cexp (-Real.pi * I * ((m : ℂ) - w) ^ 2 / t + 2 * Real.pi * I * m * α) =
      cexp (Real.pi * I * t * α ^ 2 + 2 * Real.pi * I * α * w) *
        (cexp (-Real.pi * I * (t * α + w) ^ 2 / t) * jacobiTheta₂_term m ((t * α + w) / t) (-1 / t)) := by
    intro m
    rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [hL, hR, tsum_mul_left]
  rw [← jacobiTheta₂, ← jacobiTheta₂, jacobiTheta₂_functional_equation (t * α + w) t, one_div,
    ← Complex.cpow_neg]
  ring

end AbcNumberFields.ThetaHeights
