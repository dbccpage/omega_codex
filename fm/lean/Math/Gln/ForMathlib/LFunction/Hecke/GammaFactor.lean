import Gln.ForMathlib.LFunction.Hecke.Gaussian
later_mathlib

open Complex NumberField.InfinitePlace
open scoped Real

theorem Complex.exists_differentiable_Gammaℝ_pow_mul_eq_one {r a : ℕ} (le : r ≤ a) (b : ℕ) :
    ∃ γ, Differentiable ℂ γ ∧
      ∀ s : ℂ, 0 < s.re → s ^ r * (Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b) * γ s = 1 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  let e (s : ℂ) := (Gammaℝ s)⁻¹
  have entire : Differentiable ℂ e := differentiable_Gammaℝ_inv
  refine ⟨fun s => (e (s + 2) / 2 / π) ^ r * e s ^ c * e (s + 1) ^ b, by fun_prop, fun s pos => ?_⟩
  simp only [e, Gammaℝ_add_two (ne_zero_of_re_pos pos), div_pow, inv_pow, mul_pow]
  field [ne_zero_of_re_pos pos, Gammaℝ_ne_zero_of_re_pos pos,
    Gammaℝ_ne_zero_of_re_pos (s := s + 1) (add_pos pos one_pos)]

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

theorem dedekindGammaFactor_eq (s : ℂ) :
    dedekindGammaFactor K s = exp (s * Real.log √|(discr K : ℝ)|) *
      (Gammaℝ s ^ Fintype.card (InfinitePlace K) * Gammaℝ (s + 1) ^ nrComplexPlaces K) := by
  rw [dedekindGammaFactor, ← Gammaℝ_mul_Gammaℝ_add_one, card_eq_nrRealPlaces_add_nrComplexPlaces]
  ring

@[fun_prop]
theorem differentiable_inv_dedekindGammaFactor :
    Differentiable ℂ fun s => (dedekindGammaFactor K s)⁻¹ := by
  simp only [dedekindGammaFactor, mul_inv, ← inv_pow, ← exp_neg]
  exact .mul (by fun_prop) ((differentiable_Gammaℝ_inv.pow _).mul (differentiable_Gammaℂ_inv.pow _))

theorem dedekindGammaFactor_zero : dedekindGammaFactor K 0 = 0 := by
  simp [dedekindGammaFactor_eq, Gammaℝ_def]

theorem norm_dedekindGammaFactor_add_two_le {s : ℂ} (hs : 0 < s.re) (le : ‖s‖ ≤ 5) :
    ‖dedekindGammaFactor K (s + 2)‖ ≤
      |(discr K : ℝ)| / 6 * ‖s * dedekindGammaFactor K s‖ := by
  have square : exp (2 * Real.log √|(discr K : ℝ)|) = |(discr K : ℝ)| := by
    simp [Real.log_sqrt, mul_div_cancel₀, ← ofReal_exp, Real.exp_log_eq_abs, discr_ne_zero]
  have recurrence : dedekindGammaFactor K (s + 2) = |(discr K : ℝ)| *
      ((s / (2 * π)) ^ Fintype.card (InfinitePlace K) * ((s + 1) / (2 * π)) ^ nrComplexPlaces K) *
        dedekindGammaFactor K s := by
    simp only [dedekindGammaFactor_eq, add_right_comm s 2, add_mul, exp_add, square,
      Gammaℝ_add_two (ne_zero_of_re_pos hs),
      Gammaℝ_add_two (ne_zero_of_re_pos (s := s + 1) (add_pos hs one_pos)), div_div, mul_div_assoc,
      mul_pow]
    ring
  have small (z : ℂ) : ‖z / (2 * π)‖ ≤ ‖z‖ / 6 := by
    grw [norm_div, norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le,
      ← Real.pi_gt_three]
    norm_num
  have first : ‖(s / (2 * π)) ^ Fintype.card (InfinitePlace K)‖ ≤ ‖s‖ / 6 := by
    grw [norm_pow, small, pow_le_of_le_one (by positivity) (by linarith) Fintype.card_ne_zero]
  have second : ‖((s + 1) / (2 * π)) ^ nrComplexPlaces K‖ ≤ 1 := by
    grw [norm_pow, small, norm_add_le, le]
    norm_num
  grw [recurrence, norm_mul, norm_mul, norm_mul, first, second]
  simp [field]

end NumberField
