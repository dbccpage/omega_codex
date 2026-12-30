import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.ExponentialBound
set_option autoImplicit false
open MeasureTheory Complex Real FourierTransform
noncomputable section
namespace ArtinGaloisProofs.a12_s3

def InverseLaplaceIntegral (Φ : ℂ → ℂ) (x : ℂ) : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ s : ℝ, Φ ((-2 : ℝ) + s * I) * cexp (x * ((-2 : ℝ) + s * I))

section
variable {Φ : ℂ → ℂ} {θ K : ℝ}

theorem Th_bound (hθ : 0 < θ) (hd : DifferentiableOn ℂ Φ {w | w.re < θ})
    (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    {σ : ℝ} (h1 : -2 ≤ σ) (h2 : σ ≤ θ / 2) (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
    ‖InverseLaplaceIntegral Φ (y + η * I)‖ ≤ C * Real.exp (σ * y) := by
  obtain ⟨C, hC0, hC⟩ := line_exp hθ hd hg h1 h2 η
  refine ⟨(2 * Real.pi)⁻¹ * C, by positivity, fun y => ?_⟩
  rw [InverseLaplaceIntegral, shift hθ hd hg h1 h2, norm_mul]
  have : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]; congr 1; simp [abs_of_pos Real.pi_pos]
  rw [this, mul_assoc]; gcongr; exact hC y

theorem Th_fourier (hθ : 0 < θ) (hd : DifferentiableOn ℂ Φ {w | w.re < θ})
    (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    {σ : ℝ} (h1 : -2 ≤ σ) (h2 : σ ≤ θ / 2) (η y : ℝ) :
    InverseLaplaceIntegral Φ (y + η * I) = (2 * Real.pi : ℂ)⁻¹ * cexp ((σ * y : ℝ)) *
      𝓕 (fun s : ℝ => Φ (σ + s * I) * cexp ((η * I) * (σ + s * I))) (-y / (2 * Real.pi)) := by
  rw [InverseLaplaceIntegral, shift hθ hd hg h1 h2, Real.fourier_real_eq_integral_exp_smul, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have e : ((-2 * Real.pi * s * (-y / (2 * Real.pi)) : ℝ) : ℂ) = (s * y : ℝ) := by
    congr 1; field_simp
  rw [e]
  rw [show Φ (σ + s * I) * cexp ((y + η * I) * (σ + s * I)) =
    Φ (σ + s * I) * (cexp ((η * I) * (σ + s * I)) * cexp ((σ * y : ℝ)) * cexp ((s * y : ℝ) * I)) by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring]
  ring

theorem psi_int (hθ : 0 < θ) (hd : DifferentiableOn ℂ Φ {w | w.re < θ})
    (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    {σ : ℝ} (h1 : -2 ≤ σ) (h2 : σ ≤ θ / 2) (η : ℝ) :
    Integrable (fun s : ℝ => Φ (σ + s * I) * cexp ((η * I) * (σ + s * I))) := by
  obtain ⟨C, hC⟩ := strip_bound hθ hg (η * I)
  refine (int_of_inv (line_cont hd (by linarith) _).aestronglyMeasurable (C := C) fun s => ?_).1
  have := hC (σ + s * I) (by simpa using h1) (by simpa using h2)
  simpa using this
end

theorem fourier_cont {ψ : ℝ → ℂ} (hψ : Integrable ψ) : Continuous (𝓕 ψ) := by
  have e : 𝓕 ψ = fun ξ : ℝ => ∫ v : ℝ, cexp (↑(-2 * Real.pi * v * ξ) * I) • ψ v :=
    funext (Real.fourier_real_eq_integral_exp_smul ψ)
  rw [e]
  refine continuous_of_dominated (bound := fun v => ‖ψ v‖) (fun ξ => ?_) (fun ξ => Filter.Eventually.of_forall fun v => ?_)
    hψ.norm (Filter.Eventually.of_forall fun v => by fun_prop)
  · exact (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun v : ℝ => cexp (↑(-2 * Real.pi * v * ξ) * I))).smul hψ.1
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

section
variable {Φ : ℂ → ℂ} {θ K : ℝ}

theorem Th_inv (hθ : 0 < θ) (hd : DifferentiableOn ℂ Φ {w | w.re < θ})
    (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    {σ : ℝ} (h1 : -2 < σ) (h2 : σ < θ / 2) (η s₀ : ℝ) :
    ∫ y : ℝ, InverseLaplaceIntegral Φ (y + η * I) * cexp (-((σ : ℂ) + s₀ * I) * y) = Φ (σ + s₀ * I) * cexp ((η * I) * (σ + s₀ * I)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℂ, ψ = fun s : ℝ => Φ (σ + s * I) * cexp ((η * I) * (σ + s * I)) := ⟨_, rfl⟩
  have hψi : Integrable ψ := by rw [hψ]; exact psi_int hθ hd hg h1.le h2.le η
  have hψc : Continuous ψ := by rw [hψ]; exact line_cont hd (by linarith) (η * I)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hF : ∀ ξ : ℝ, 𝓕 ψ ξ = (2 * Real.pi : ℂ) * cexp (((-σ * (-2 * Real.pi * ξ)) : ℝ)) *
      InverseLaplaceIntegral Φ (((-2 * Real.pi * ξ) : ℝ) + η * I) := by
    intro ξ
    rw [Th_fourier hθ hd hg h1.le h2.le η (-2 * Real.pi * ξ), ← hψ]
    have e : -(-2 * Real.pi * ξ) / (2 * Real.pi) = ξ := by field_simp
    rw [e]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
    have hexp : cexp ↑(-σ * (-2 * Real.pi * ξ)) * cexp ↑(σ * (-2 * Real.pi * ξ)) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
    calc 𝓕 ψ ξ = ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹) * (cexp ↑(-σ * (-2 * Real.pi * ξ)) *
          cexp ↑(σ * (-2 * Real.pi * ξ))) * 𝓕 ψ ξ := by rw [hexp, mul_inv_cancel₀ h2pi, one_mul, one_mul]
      _ = _ := by ring
  obtain ⟨C₁, hC₁0, hC₁⟩ := Th_bound hθ hd hg (σ := (σ - 2) / 2) (by linarith) (by linarith) η
  obtain ⟨C₂, hC₂0, hC₂⟩ := Th_bound hθ hd hg (σ := θ / 2) (by linarith) le_rfl η
  set δ := min (σ - (σ - 2) / 2) (θ / 2 - σ)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨C₃, hC₃0, hC₃⟩ := exp_abs_inv hδ
  have hyb : ∀ y : ℝ, Real.exp (-σ * y) * ‖InverseLaplaceIntegral Φ (y + η * I)‖ ≤ (C₁ + C₂) * Real.exp (-δ * |y|) := by
    intro y
    rcases le_or_gt 0 y with hy | hy
    · have := hC₁ y
      calc Real.exp (-σ * y) * ‖InverseLaplaceIntegral Φ (y + η * I)‖ ≤ Real.exp (-σ * y) * (C₁ * Real.exp ((σ - 2) / 2 * y)) := by gcongr
        _ = C₁ * Real.exp (((σ - 2) / 2 - σ) * y) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ ≤ (C₁ + C₂) * Real.exp (-δ * |y|) := by
          refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
          rw [abs_of_nonneg hy]; have : δ ≤ σ - (σ - 2) / 2 := min_le_left _ _; nlinarith
    · have := hC₂ y
      calc Real.exp (-σ * y) * ‖InverseLaplaceIntegral Φ (y + η * I)‖ ≤ Real.exp (-σ * y) * (C₂ * Real.exp (θ / 2 * y)) := by gcongr
        _ = C₂ * Real.exp ((θ / 2 - σ) * y) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ ≤ (C₁ + C₂) * Real.exp (-δ * |y|) := by
          refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
          rw [abs_of_neg hy]; have : δ ≤ θ / 2 - σ := min_le_right _ _; nlinarith
  have hFb : ∀ ξ : ℝ, ‖𝓕 ψ ξ‖ ≤ (2 * Real.pi * (C₁ + C₂) * C₃) * (1 + ξ ^ 2)⁻¹ := by
    intro ξ
    rw [hF ξ, norm_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re]
    have n2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos hpi]
    rw [n2]
    have h3 := hyb (-2 * Real.pi * ξ)
    have h4 := hC₃ (-2 * Real.pi * ξ)
    have h5 : (1 + (-2 * Real.pi * ξ) ^ 2)⁻¹ ≤ (1 + ξ ^ 2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      have : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg ξ]
    calc 2 * Real.pi * Real.exp (-σ * (-2 * Real.pi * ξ)) * ‖InverseLaplaceIntegral Φ (↑(-2 * Real.pi * ξ) + ↑η * I)‖
        = 2 * Real.pi * (Real.exp (-σ * (-2 * Real.pi * ξ)) * ‖InverseLaplaceIntegral Φ (↑(-2 * Real.pi * ξ) + ↑η * I)‖) := by ring
      _ ≤ 2 * Real.pi * ((C₁ + C₂) * (C₃ * (1 + ξ ^ 2)⁻¹)) := by
          have h6 : Real.exp (-δ * |-2 * Real.pi * ξ|) ≤ C₃ * (1 + ξ ^ 2)⁻¹ :=
            h4.trans (mul_le_mul_of_nonneg_left h5 hC₃0.le)
          exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h6 (by positivity))) (by positivity)
      _ = _ := by ring
  have hFi : Integrable (𝓕 ψ) := (int_of_inv (fourier_cont hψi).aestronglyMeasurable hFb).1
  have h := hψi.fourierInv_fourier_eq hFi (hψc.continuousAt (x := s₀))
  rw [Real.fourierInv_eq'] at h
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial] at h
  have e1 : ∀ y : ℝ, InverseLaplaceIntegral Φ (y + η * I) * cexp (-((σ : ℂ) + s₀ * I) * y) = (2 * Real.pi : ℂ)⁻¹ *
      (cexp (↑(2 * Real.pi * (s₀ * ((-1 / (2 * Real.pi)) * y))) * I) * 𝓕 ψ ((-1 / (2 * Real.pi)) * y)) := by
    intro y
    rw [Th_fourier hθ hd hg h1.le h2.le η y, ← hψ]
    have e : -y / (2 * Real.pi) = -1 / (2 * Real.pi) * y := by ring
    rw [e]
    have hx : cexp ↑(σ * y) * cexp (-(↑σ + ↑s₀ * I) * ↑y) =
        cexp (↑(2 * Real.pi * (s₀ * ((-1 / (2 * Real.pi)) * y))) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
    rw [← hx]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e1), integral_const_mul,
    Measure.integral_comp_mul_left (fun ξ : ℝ => cexp (↑(2 * Real.pi * (s₀ * ξ)) * I) * 𝓕 ψ ξ) (-1 / (2 * Real.pi))]
  have e3 : |(-1 / (2 * Real.pi))⁻¹| = 2 * Real.pi := by
    rw [show (-1 / (2 * Real.pi))⁻¹ = -(2 * Real.pi) by field_simp, abs_neg, abs_of_pos (by positivity)]
  rw [e3, Complex.real_smul]
  have e4 : ∫ ξ : ℝ, cexp (↑(2 * Real.pi * (s₀ * ξ)) * I) * 𝓕 ψ ξ = ψ s₀ := by
    rw [← h]
  rw [e4, ← mul_assoc]
  have : (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0))
  rw [this, one_mul, hψ]
end
end ArtinGaloisProofs.a12_s3
