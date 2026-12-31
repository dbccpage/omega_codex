import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.IntegralInterchange

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

lemma ch0 (s : ℝ) (t : 𝕜ˣ) : ch ((0 : ℤ), ((s : ℝ) : ℂ)) t = ((md t.val ^ s : ℝ) : ℂ) := by
  unfold ch
  rw [Real.rpow_def_of_pos (md_pos t.ne_zero)]
  simp [mul_comm]

lemma integrable_kernel_mul_modulus_rpow (hch : ModulusCharacterKernelRules) (hcv : UnitsConvolutionRules) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (k : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k)
    (s : ℝ) : IUc μ (fun u => k u * ((md u.val ^ s : ℝ) : ℂ)) := by
  have h1 := ((hch 𝕜).2.2.2.2.2.2.2 k hk).1 ((0 : ℤ), ((s : ℝ) : ℂ))
  have h2 := (hcv 𝕜 μ hμ _ k h1 hk).1
  simpa only [ch0] using h2

lemma det_meas [MeasurableSpace 𝕜] [BorelSpace 𝕜] (n : ℕ) : Measurable fun x : Mx n 𝕜 => (of x).det := by
  have : Continuous fun x : Mx n 𝕜 => (of x).det := Continuous.matrix_det (continuous_id)
  exact this.measurable

lemma detUnit_unit_val {n : ℕ} (x : Mx n 𝕜) (h : IsUnit (of x)) : (dt h.unit).val = (of x).det := by
  simp [dt]

theorem main : ModulusCharacterKernelRules → UnitsIntegralIsHaar → UnitsConvolutionRules → MatrixSchwartzFourierInversion → St_gi → WeakEquationConvolution := by
  intro hch _ hcv hfm hgi 𝕜 _ _ _ μ hμ n H _ j w k kL kR hw hk hkL hkR hFE a Ψ g
  have := hμ.1
  obtain ⟨σ, -, i1, -, -⟩ := hgi 𝕜 μ hμ.1 n H j w hw (((n : ℝ) - 1) / 2) Ψ g
  obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hμ n Ψ
  obtain ⟨σ', -, -, i2, -⟩ := hgi 𝕜 μ hμ.1 n H j w hw (((n : ℝ) + 1) / 2) Ψ' g
  obtain ⟨C, hC⟩ := hkL.2 σ
  obtain ⟨C', hC'⟩ := hkR.2 (-σ')
  have s1 := swap μ n (fun x => Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) dt (fun x => (of x).det) (det_meas n)
    detUnit_unit_val k kL a σ C (by
      refine (congrArg (IGc μ) (funext fun x => ?_)).mp i1
      rw [Real.rpow_add (md_pos (dt x).ne_zero)]; push_cast; ring) (integrable_kernel_mul_modulus_rpow hch hcv μ hμ.1 k hk _) hkL.1 hC
  have s2 := swap μ n (fun x => MatrixFourierTransform₂ μ Ψ x.val * w (g * j x⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ)) (fun x => (dt x)⁻¹)
    (fun x => ((of x).det)⁻¹) (det_meas n).inv (fun x h => by rw [Units.val_inv_eq_inv_val, detUnit_unit_val]) k kR a (-σ') C' (by
      refine (congrArg (IGc μ) (funext fun x => ?_)).mp i2
      have hx : Ψ' x.val = MatrixFourierTransform₂ μ Ψ x.val := hΨ' x.val
      rw [Real.rpow_add (md_pos (dt x).ne_zero), hx, Units.val_inv_eq_inv_val, modulus_inv₃, Real.inv_rpow (modulus_nonneg₆ _), Real.rpow_neg (modulus_nonneg₆ _), inv_inv]
      push_cast; ring) (integrable_kernel_mul_modulus_rpow hch hcv μ hμ.1 k hk _) hkR.1 hC'
  have e1 : (fun x : GL (Fin n) 𝕜 => Ψ x.val * w (g * j x) * cvU μ k kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) =
      fun x => Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * cvU μ k kL (a * dt x) := funext fun x => by ring
  have e2 : (fun y : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹) * cvU μ k kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) =
      fun x => MatrixFourierTransform₂ μ Ψ x.val * w (g * j x⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) * cvU μ k kR (a * (dt x)⁻¹) := funext fun x => by
    rw [div_eq_mul_inv]; ring
  rw [e1, e2, s1, s2]
  congr 1
  funext u
  congr 1
  have h := hFE (a / u) Ψ g
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1; funext x; ring
  · congr 1; funext x; rw [div_eq_mul_inv (a / u)]; ring

end GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation
