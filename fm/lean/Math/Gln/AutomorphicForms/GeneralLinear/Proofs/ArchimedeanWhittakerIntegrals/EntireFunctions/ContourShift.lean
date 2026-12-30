import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex MeasureTheory Set
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireContourShift

lemma gz : Tendsto (fun T : ℝ => Real.exp (-T ^ 2 / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => T ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (two_ne_zero)).atTop_div_const (by norm_num)
  have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  refine h2.congr fun T => ?_
  simp only [Function.comp]
  congr 1; ring

lemma integrable_vertical_line_of_gaussian_decay (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)) (σ : ℝ) :
    Integrable fun y : ℝ => F (σ + y * I) := by
  obtain ⟨C, hC⟩ := hb σ σ
  have hg : Integrable fun y : ℝ => C * Real.exp (-(1 / 2) * y ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine hg.mono' (by have := hF.continuous; fun_prop) (Eventually.of_forall fun y => ?_)
  have := hC (σ + y * I) (by simp) (by simp)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add, add_zero] at this
  refine this.trans (le_of_eq ?_)
  congr 2; ring

lemma hor (F : ℂ → ℂ)
    (hb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)) (σ σ' : ℝ) (e : ℝ)
    (he : e ^ 2 = 1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in σ..σ', F (x + ((e * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb (min σ σ') (max σ σ')
  have hz : Tendsto (fun T : ℝ => C * Real.exp (-T ^ 2 / 2) * |σ' - σ|) atTop (𝓝 0) := by
    simpa using (gz.const_mul C).mul_const |σ' - σ|
  refine squeeze_zero_norm (fun T => ?_) hz
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc, mem_Ioc] at hx
  have := hC (x + ((e * T : ℝ) : ℂ) * I) (by simpa using hx.1.le) (by simpa using hx.2)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add, add_zero] at this
  rwa [mul_pow, he, one_mul] at this

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.St_sh := by
  intro F hF hb σ σ'
  have hr : ∀ T : ℝ, (∫ x : ℝ in σ..σ', F (x + (((-1) * T : ℝ) : ℂ) * I)) - (∫ x : ℝ in σ..σ', F (x + ((1 * T : ℝ) : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, F (σ' + y * I)) - I • (∫ y : ℝ in (-T)..T, F (σ + y * I)) = 0 := by
    intro T
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (σ + ((-T : ℝ) : ℂ) * I) (σ' + (T : ℂ) * I)
      hF.differentiableOn
    simpa using this
  have h1 := hor F hb σ σ' (-1) (by norm_num)
  have h2 := hor F hb σ σ' 1 (by norm_num)
  have h3 := intervalIntegral_tendsto_integral (integrable_vertical_line_of_gaussian_decay F hF hb σ') tendsto_neg_atTop_atBot tendsto_id
  have h4 := intervalIntegral_tendsto_integral (integrable_vertical_line_of_gaussian_decay F hF hb σ) tendsto_neg_atTop_atBot tendsto_id
  have h5 := ((h1.sub h2).add (h3.const_smul I)).sub (h4.const_smul I)
  have h6 : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 (0 - 0 + I • (∫ y : ℝ, F (σ' + y * I)) - I • ∫ y : ℝ, F (σ + y * I))) :=
    h5.congr fun T => by simpa using hr T
  have h7 := tendsto_nhds_unique h6 tendsto_const_nhds
  have h8 : I * ((∫ y : ℝ, F (σ' + y * I)) - ∫ y : ℝ, F (σ + y * I)) = 0 := by
    rw [← h7]; simp only [smul_eq_mul]; ring
  have h9 := (mul_eq_zero.mp h8).resolve_left I_ne_zero
  exact (sub_eq_zero.mp h9).symm

end GeneralLinearForms.Proofs₂.EntireContourShift
