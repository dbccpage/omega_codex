import Mathlib

open Function
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianDecay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma hasTemperateGrowth_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : E → F}
    (hP : P.HasTemperateGrowth) : (fderiv ℝ P).HasTemperateGrowth := by
  refine ⟨hP.1.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨k, C, h⟩ := hP.2 (n + 1)
  exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact h x⟩

theorem decay_of (e : E → ℝ) (L : E → E →L[ℝ] ℝ) (he : ∀ x, HasFDerivAt e (e x • L x) x)
    (hL : L.HasTemperateGrowth) (hdec : ∀ N : ℕ, ∃ C, ∀ x, (1 + ‖x‖) ^ N * |e x| ≤ C) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E → F), P.HasTemperateGrowth →
      ∀ k : ℕ, ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => e x • P x) x‖ ≤ C := by
  induction n with
  | zero =>
    intro F _ _ P hP k
    obtain ⟨m, C', h⟩ := hP.2 0
    obtain ⟨D, hD⟩ := hdec (k + m)
    refine ⟨|C'| * D, fun x => ?_⟩
    have hx := norm_nonneg x
    have h' : ‖P x‖ ≤ |C'| * (1 + ‖x‖) ^ m := by
      have := h x
      rw [norm_iteratedFDeriv_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs]
    calc ‖x‖ ^ k * (|e x| * ‖P x‖) ≤ (1 + ‖x‖) ^ k * (|e x| * (|C'| * (1 + ‖x‖) ^ m)) := by
          gcongr; linarith
      _ = |C'| * ((1 + ‖x‖) ^ (k + m) * |e x|) := by rw [pow_add]; ring
      _ ≤ |C'| * D := mul_le_mul_of_nonneg_left (hD x) (abs_nonneg _)
  | succ n ih =>
    intro F _ _ P hP k
    have hfd : fderiv ℝ (fun x => e x • P x)
        = fun x => e x • (fderiv ℝ P x + ContinuousLinearMap.smulRightL ℝ E F (L x) (P x)) := by
      funext x
      have hPd : HasFDerivAt P (fderiv ℝ P x) x :=
        (hP.1.differentiable (by simp) x).hasFDerivAt
      refine ((he x).smul hPd).fderiv.trans ?_
      ext v
      simp [smul_smul, mul_comm]
    have hP2 : (fun x => fderiv ℝ P x + ContinuousLinearMap.smulRightL ℝ E F (L x) (P x)).HasTemperateGrowth :=
      (hasTemperateGrowth_fderiv hP).add ((ContinuousLinearMap.smulRightL ℝ E F).bilinear_hasTemperateGrowth hL hP)
    obtain ⟨C, hC⟩ := ih (E →L[ℝ] F) _ hP2 k
    refine ⟨C, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfd]
    exact hC x

lemma gauss_dec {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∃ C, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ N * Real.exp (-b * r ^ 2) ≤ C := by
  refine ⟨N.factorial / (2 * b) ^ N * Real.exp (3 * b), fun r hr => ?_⟩
  have h1 : (2 * b * (1 + r)) ^ N / N.factorial ≤ Real.exp (2 * b * (1 + r)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) N
  have h2 : (1 + r) ^ N ≤ N.factorial / (2 * b) ^ N * Real.exp (2 * b * (1 + r)) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc (1 + r) ^ N * Real.exp (-b * r ^ 2)
      ≤ N.factorial / (2 * b) ^ N * Real.exp (2 * b * (1 + r)) * Real.exp (-b * r ^ 2) := by gcongr
    _ = N.factorial / (2 * b) ^ N * Real.exp (2 * b * (1 + r) + -b * r ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
        gcongr
        nlinarith [sq_nonneg (r - 1)]

end GeneralLinearForms.Proofs₂.GaussianDecay
