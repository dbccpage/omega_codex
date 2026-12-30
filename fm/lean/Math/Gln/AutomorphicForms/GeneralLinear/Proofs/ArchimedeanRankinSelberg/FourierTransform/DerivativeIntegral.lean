import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FourierTransform.DerivativeDecay

open Filter Complex MeasureTheory
open scoped Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierTransformSmoothAtInfinity

theorem wt1 (y : ℝ) (hy : |y| ≤ 1) : 1 ≤ 4 * ((1 + |y|) ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith [abs_nonneg y]

theorem wt2 (y : ℝ) (hy : 1 < |y|) : (y⁻¹) ^ 2 ≤ 4 * ((1 + |y|) ^ 2)⁻¹ := by
  have : 0 < |y| := by linarith
  rw [inv_pow, ← sq_abs y, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem wt {ψ : ℝ → ℂ} {D : ℝ} (hD : 0 ≤ D) (h1 : ∀ y : ℝ, |y| ≤ 1 → ‖ψ y‖ ≤ D) (h2 : ∀ y : ℝ, 1 < |y| → ‖ψ y‖ ≤ D * (y⁻¹) ^ 2) (y : ℝ) :
    ‖ψ y‖ ≤ 4 * D * ((1 + |y|) ^ 2)⁻¹ := by
  rcases le_or_gt |y| 1 with hy | hy
  · calc ‖ψ y‖ ≤ D * 1 := by rw [mul_one]; exact h1 y hy
      _ ≤ D * (4 * ((1 + |y|) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (wt1 y hy) hD
      _ = _ := by ring
  · calc ‖ψ y‖ ≤ D * (y⁻¹) ^ 2 := h2 y hy
      _ ≤ D * (4 * ((1 + |y|) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (wt2 y hy) hD
      _ = _ := by ring

theorem integrable_one_add_abs_rpow_neg (r : ℝ) (hr : 1 < r) : Integrable fun y : ℝ => (1 + |y|) ^ (-r) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using this

theorem iw2 : Integrable fun y : ℝ => ((1 + |y|) ^ 2)⁻¹ := by
  have := integrable_one_add_abs_rpow_neg 2 (by norm_num)
  refine this.congr (Eventually.of_forall fun y => ?_)
  show (1 + |y|) ^ (-2 : ℝ) = ((1 + |y|) ^ 2)⁻¹
  rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem integ0 {ψ : ℝ → ℂ} (hc : Continuous ψ) {D : ℝ} (h : ∀ y, ‖ψ y‖ ≤ D * ((1 + |y|) ^ 2)⁻¹) : Integrable ψ :=
  (iw2.const_mul D).mono' hc.aestronglyMeasurable (Eventually.of_forall h)

theorem integ {ψ : ℝ → ℂ} (hc : Continuous ψ) {B : ℝ} (h : ∀ y : ℝ, 1 < |y| → ‖ψ y‖ ≤ B * (y⁻¹) ^ 2) : Integrable ψ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine integ0 hc (wt (D := |M| + |B|) (by positivity) (fun y hy => ?_) fun y hy => ?_)
  · exact (hM y (abs_le.1 hy)).trans (by linarith [le_abs_self M, abs_nonneg B])
  · exact (h y hy).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B, abs_nonneg M]) (sq_nonneg _))

theorem upper_bound₂ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (u : ℝ) : ‖exp (-(2 * Real.pi * I * u)) - 1‖ ≤ 2 * Real.pi * |u| ^ (1 - θ) := by
  have e : exp (-(2 * Real.pi * I * u)) = exp (I * ((-(2 * Real.pi * u) : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have hp := Real.pi_gt_three
  rcases le_or_gt |u| 1 with hu | hu
  · have a1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(2 * Real.pi * u))
    rw [← e, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a1
    have a2 := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg u) hu (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ ≤ 1)
    rw [Real.rpow_one] at a2
    exact a1.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
  · have a1 : ‖exp (-(2 * Real.pi * I * u)) - 1‖ ≤ 1 + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (by simp))
      rw [e, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have a2 := Real.one_le_rpow hu.le (by linarith : 0 ≤ 1 - θ)
    nlinarith

theorem fin {g : ℝ → ℂ} (hc : Continuous g) {D : ℝ} (hD : 0 ≤ D) (h : ∀ y, ‖g y‖ ≤ D * ((1 + |y|) ^ 2)⁻¹) (h0 : ∫ y, g y = 0)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (τ : ℝ) :
    ‖∫ y : ℝ, g y * exp (-(2 * Real.pi * I * τ * y))‖ ≤ D * (2 * Real.pi) * (∫ y : ℝ, (1 + |y|) ^ (-(1 + θ))) * |τ| ^ (1 - θ) := by
  have hg : Integrable g := integ0 hc h
  have hce : Continuous fun y : ℝ => g y * exp (-(2 * Real.pi * I * τ * y)) := by fun_prop
  have hge : Integrable fun y : ℝ => g y * exp (-(2 * Real.pi * I * τ * y)) := by
    refine integ0 hce (D := D) fun y => ?_
    rw [norm_mul, show -(2 * Real.pi * I * τ * y) = ((-(2 * Real.pi * τ * y) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact h y
  have e1 : ∫ y : ℝ, g y * exp (-(2 * Real.pi * I * τ * y)) = ∫ y : ℝ, (g y * exp (-(2 * Real.pi * I * τ * y)) - g y) := by
    rw [integral_sub hge hg, h0, sub_zero]
  rw [e1]
  have hi := ((integrable_one_add_abs_rpow_neg (1 + θ) (by linarith)).const_mul (D * (2 * Real.pi) * |τ| ^ (1 - θ)))
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · have b1 := upper_bound₂ θ hθ.le hθ1 (τ * y)
    rw [show (2 * Real.pi * I * ((τ * y : ℝ) : ℂ)) = 2 * Real.pi * I * τ * y by push_cast; ring, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at b1
    have b2 : |y| ^ (1 - θ) ≤ (1 + |y|) ^ (1 - θ) := Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by linarith)
    have b3 : (1 + |y|) ^ (1 - θ) * ((1 + |y|) ^ 2)⁻¹ = (1 + |y|) ^ (-(1 + θ)) := by
      have hp : (0 : ℝ) < 1 + |y| := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]; congr 1; push_cast; ring
    have ht : 0 ≤ |τ| ^ (1 - θ) := Real.rpow_nonneg (abs_nonneg _) _
    have hw : 0 ≤ ((1 + |y|) ^ 2)⁻¹ := by positivity
    have hp := Real.pi_pos
    rw [show g y * exp (-(2 * Real.pi * I * τ * y)) - g y = g y * (exp (-(2 * Real.pi * I * τ * y)) - 1) by ring, norm_mul, ← b3]
    calc ‖g y‖ * ‖exp (-(2 * Real.pi * I * τ * y)) - 1‖
        ≤ (D * ((1 + |y|) ^ 2)⁻¹) * (2 * Real.pi * (|τ| ^ (1 - θ) * (1 + |y|) ^ (1 - θ))) :=
          mul_le_mul (h y) (b1.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]; ring

theorem four (f : ℝ → ℂ) (τ : ℝ) : ∫ y : ℝ, f y * exp (-(2 * Real.pi * I * τ * y)) = 𝓕 f τ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show f y * _ = _ • f y
  rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

theorem integral_deriv_eq_zero_of_eq_comp_inv {φ₀ H : ℝ → ℂ} (h1 : Sm φ₀) (h2 : Sm H) (h : ∀ y : ℝ, 1 ≤ |y| → φ₀ y = H y⁻¹) (hi : Integrable (deriv φ₀)) :
    ∫ y, deriv φ₀ y = 0 := by
  have hc : ContinuousAt H 0 := h2.continuous.continuousAt
  have t1 : Tendsto φ₀ atTop (𝓝 (H 0)) := by
    refine (hc.tendsto.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact (h y (hy.trans (le_abs_self y))).symm
  have t2 : Tendsto φ₀ atBot (𝓝 (H 0)) := by
    refine (hc.tendsto.comp tendsto_inv_atBot_zero).congr' ?_
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
    exact (h y (by linarith [neg_le_abs y])).symm
  rw [integral_of_hasDerivAt_of_tendsto (fun x => (differentiable_of_smooth h1 x).hasDerivAt) hi t2 t1, sub_self]

end GeneralLinearForms.Proofs₂.FourierTransformSmoothAtInfinity
