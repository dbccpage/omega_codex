import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.WeightOrthogonality

open Filter Complex MeasureTheory Set
open scoped Topology FourierTransform Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformInversion
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform

theorem inv' (g : ℝ → ℂ) (hc : Continuous g) (hi : Integrable g) (hH : Integrable (RealLineFourierIntegral g)) (τ : ℝ) :
    ∫ u : ℝ, RealLineFourierIntegral g u * exp (-(τ * I * u)) = 2 * π * g τ := by
  have hF : 𝓕 g = fun w => RealLineFourierIntegral g ((-(2 * π)) * w) := by
    ext w; rw [four]; congr 1; ring
  have hFi : Integrable (𝓕 g) := by
    rw [hF]; exact hH.comp_mul_left' (by simp [Real.pi_ne_zero])
  have h := congrFun (hc.fourierInv_fourier_eq hi hFi) τ
  rw [Real.fourierInv_eq'] at h
  have h2 := Measure.integral_comp_mul_left (fun u : ℝ => RealLineFourierIntegral g u * exp (-(τ * I * u))) (-(2 * π))
  have h3 : (∫ x : ℝ, RealLineFourierIntegral g (-(2 * π) * x) * exp (-(τ * I * ((-(2 * π) * x : ℝ) : ℂ)))) = g τ := by
    rw [← h]
    congr 1; ext v
    rw [hF, smul_eq_mul, mul_comm]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [h3] at h2
  have hp : |(-(2 * π))⁻¹| = (2 * π)⁻¹ := by
    rw [abs_inv, abs_neg, abs_of_pos (by positivity)]
  rw [hp] at h2
  rw [h2, real_smul]
  push_cast
  field_simp

theorem integrableOn_div_Ioi_iff_integrable_comp_exp (F : ℝ → ℂ) : IntegrableOn (fun r : ℝ => F r / r) (Ioi 0) ↔ Integrable (fun u => F (Real.exp u)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r : ℝ => F r / r)
  rw [image_univ, Real.range_exp, integrableOn_univ] at h
  rw [h]
  refine integrable_congr (Eventually.of_forall fun u => ?_)
  simp only [abs_of_pos (Real.exp_pos u), real_smul]
  have : ((Real.exp u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos u).ne'
  field_simp

section
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜)

theorem IU_add_of_IUc (k1 k2 : 𝕜ˣ → ℂ) (h1 : IUc μ k1) (h2 : IUc μ k2) :
    UnitsIntegral μ (fun t => k1 t + k2 t) = UnitsIntegral μ k1 + UnitsIntegral μ k2 := by
  unfold UnitsIntegral
  rw [← integral_add h1 h2]
  congr 1; ext t
  by_cases h : t = 0 <;> simp [h, add_div]

theorem wt0 : wt 𝕜 0 = 0 := by simp [wt]

variable (hch : ModulusCharacterKernelRules) (c : ℝ) (hc : 0 < c)
    (hp : ∀ (i : ℤ) (F : ℝ → ℂ), UnitsIntegral μ (fun t : 𝕜ˣ => ch (i, 0) t * F (md t.val)) =
        (if wt 𝕜 i = 0 then c * ∫ r in Ioi (0 : ℝ), F r / r else 0) ∧
      (ContinuousOn F (Ioi 0) → IntegrableOn (fun r => F r / r) (Ioi 0) → IUc μ fun t : 𝕜ˣ => ch (i, 0) t * F (md t.val)))
include hch hp

theorem unitsIntegral_comp_log_modulus (h : ℝ → ℂ) : UnitsIntegral μ (fun t : 𝕜ˣ => h (Real.log (md t.val))) = c * ∫ u, h u := by
  obtain ⟨-, -, -, -, -, hw, -, -⟩ := hch 𝕜
  have := (hp 0 (fun r => h (Real.log r))).1
  rw [if_pos wt0, cov] at this
  simpa only [hw 0 _ wt0, one_mul, Real.log_exp] using this

theorem unitsIntegrable_comp_log_modulus (h : ℝ → ℂ) (h1 : Continuous h) (h2 : Integrable h) : IUc μ (fun t : 𝕜ˣ => h (Real.log (md t.val))) := by
  obtain ⟨-, -, -, -, -, hw, -, -⟩ := hch 𝕜
  have := (hp 0 (fun r => h (Real.log r))).2
    (h1.comp_continuousOn (Real.continuousOn_log.mono fun x hx => (ne_of_gt hx : x ≠ 0)))
    ((integrableOn_div_Ioi_iff_integrable_comp_exp _).2 (by simpa only [Real.log_exp] using h2))
  simpa only [hw 0 _ wt0, one_mul] using this

include hc in
theorem integrable_of_unitsIntegrable_comp_log_modulus (h : ℝ → ℂ) (h1 : IUc μ (fun t : 𝕜ˣ => h (Real.log (md t.val)))) : Integrable h := by
  by_contra hn
  set h0 : ℝ → ℂ := fun u => ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ) with hh0
  have c0 : Continuous h0 := by fun_prop
  have i0 : Integrable h0 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).ofReal
  have v0 : ∫ u, h0 u ≠ 0 := by
    have e : ∫ u, h0 u = ((∫ u : ℝ, Real.exp (-1 * u ^ 2) : ℝ) : ℂ) := integral_ofReal
    rw [e, integral_gaussian]
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have hn' : ¬ Integrable (fun u => h u + h0 u) := fun hh => hn (by
    have := hh.sub i0
    convert this using 1; ext u; simp)
  have e1 := unitsIntegral_comp_log_modulus μ hch c hp (fun u => h u + h0 u)
  rw [integral_undef hn', IU_add_of_IUc μ _ _ h1 (unitsIntegrable_comp_log_modulus μ hch c hp h0 c0 i0), unitsIntegral_comp_log_modulus μ hch c hp h, unitsIntegral_comp_log_modulus μ hch c hp h0,
    integral_undef hn] at e1
  simp only [mul_zero, zero_add, mul_eq_zero, ofReal_eq_zero] at e1
  rcases e1 with e1 | e1
  · exact hc.ne' e1
  · exact v0 e1

end

end GeneralLinearForms.Proofs₂.MellinTransformInversion
