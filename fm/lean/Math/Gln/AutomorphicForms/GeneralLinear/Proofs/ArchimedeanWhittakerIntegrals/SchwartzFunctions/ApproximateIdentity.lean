import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzApproximateIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

def gr (u : 𝕜) : ℝ := Real.exp (-Real.pi * dd 𝕜 * ‖u‖ ^ 2)

theorem wt0 : wt 𝕜 0 = 0 := by unfold wt; split_ifs <;> simp

theorem gaussian_zero_eq_real (u : 𝕜) : gau 0 u = (gr u : ℂ) := by
  unfold gau gr; rw [wt0, pow_zero, one_mul]

theorem gr_pos (u : 𝕜) : 0 < gr u := Real.exp_pos _

theorem gr_cont : Continuous (gr : 𝕜 → ℝ) := by unfold gr; fun_prop

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem sc [μ.IsAddHaarMeasure] (f : 𝕜 → ℂ) (ε : ℝ) (hε : 0 < ε) : ∫ x, f ((ε : 𝕜) * x) ∂μ = ((ε ^ dd 𝕜)⁻¹ : ℝ) * ∫ x, f x ∂μ := by
  have := Measure.integral_comp_smul_of_nonneg μ f ε (hR := hε.le)
  simp only [RCLike.real_smul_eq_coe_mul] at this
  rw [this]; rfl

theorem first (hgf : WeightedGaussianFourier) (h : IsSelfDualMeasure μ) (ε : ℝ) (s : 𝕜) (hε : 0 < ε) :
    ∫ r, gau 0 ((ε : 𝕜) * r) * ek (r * s) ∂μ = ((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s) := by
  haveI := h.1
  have h1 := sc μ (fun x => gau 0 x * ek (x * ((ε : 𝕜)⁻¹ * s))) ε hε
  have h2 := hgf 𝕜 μ h 0 ((ε : 𝕜)⁻¹ * s)
  unfold F1 at h2
  rw [h2, wt0, pow_zero, one_mul, neg_zero] at h1
  rw [← h1]
  congr 1; funext r
  have he : (ε : 𝕜) ≠ 0 := by exact_mod_cast hε.ne'
  congr 2; field_simp

theorem integral_mul_rescaled_gaussian [μ.IsAddHaarMeasure] (G : 𝕜 → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∫ s, G s * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s)) ∂μ = ∫ u, G ((ε : 𝕜) * u) * (gr u : ℂ) ∂μ := by
  have h1 := sc μ (fun s => G s * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s))) ε hε
  have he : (ε : 𝕜) ≠ 0 := by exact_mod_cast hε.ne'
  have hp : ((ε ^ dd 𝕜 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hε _).ne'
  have h3 : ∫ x, G ((ε : 𝕜) * x) * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * ((ε : 𝕜) * x))) ∂μ = ((ε ^ dd 𝕜)⁻¹ : ℝ) * ∫ u, G ((ε : 𝕜) * u) * (gr u : ℂ) ∂μ := by
    rw [← integral_const_mul]
    congr 1; funext x
    rw [inv_mul_cancel_left₀ he, gaussian_zero_eq_real]; ring
  rw [h3] at h1
  have hq : (((ε ^ dd 𝕜)⁻¹ : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_inv]; exact inv_ne_zero hp
  exact (mul_left_cancel₀ hq h1).symm

theorem dom [μ.IsAddHaarMeasure] (hs : GaussianIsSchwartz) (B : ℝ) (M : ℕ) : Integrable (fun u : 𝕜 => B * (1 + ‖u‖) ^ M * gr u) μ := by
  obtain ⟨Φ, hΦ⟩ := hs 𝕜 0
  have hn : ∀ u, ‖Φ u‖ = gr u := fun u => by
    rw [hΦ, gaussian_zero_eq_real, Complex.norm_real, Real.norm_of_nonneg (gr_pos u).le]
  have i0 : Integrable (fun u : 𝕜 => gr u) μ := by
    have := Φ.integrable_pow_mul μ 0
    simpa [hn] using this
  have i1 : Integrable (fun u : 𝕜 => ‖u‖ ^ M * gr u) μ := by
    have := Φ.integrable_pow_mul μ M
    simpa [hn] using this
  have i2 : Integrable (fun u : 𝕜 => (1 + ‖u‖) ^ M * gr u) μ := by
    refine Integrable.mono' ((i0.add i1).const_mul (2 ^ (M - 1) : ℝ)) (by have := gr_cont (𝕜 := 𝕜); exact (by fun_prop : Continuous fun u : 𝕜 => (1 + ‖u‖) ^ M * gr u).aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
    have h1 := add_pow_le (zero_le_one (α := ℝ)) (norm_nonneg u) M
    rw [Real.norm_of_nonneg (by have := gr_pos u; positivity)]
    calc (1 + ‖u‖) ^ M * gr u ≤ (2 ^ (M - 1) * (1 ^ M + ‖u‖ ^ M)) * gr u := mul_le_mul_of_nonneg_right h1 (gr_pos u).le
      _ = _ := by simp only [Pi.add_apply, one_pow]; ring
  simpa [mul_assoc] using i2.const_mul B

theorem int1 (h : IsSelfDualMeasure μ) : ∫ u : 𝕜, (gr u : ℂ) ∂μ = 1 := by
  have := integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun u : 𝕜 => gr u)
  rw [show (∫ u : 𝕜, (gr u : ℂ) ∂μ) = ((∫ u : 𝕜, gr u ∂μ : ℝ) : ℂ) from this]; unfold gr; rw [h.2]; simp

theorem bd (G : 𝕜 → ℂ) (B : ℝ) (M : ℕ) (hB : ∀ s, ‖G s‖ ≤ B * (1 + ‖s‖) ^ M) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) (u : 𝕜) :
    ‖G ((ε : 𝕜) * u) * (gr u : ℂ)‖ ≤ B * (1 + ‖u‖) ^ M * gr u := by
  have hB0 : 0 ≤ B := by have := hB 0; simp at this; exact (norm_nonneg _).trans this
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gr_pos u).le]
  refine mul_le_mul_of_nonneg_right ((hB _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hB0)) (gr_pos u).le
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos h0]
  have := mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
  linarith

theorem meas (G : 𝕜 → ℂ) (hG : Continuous G) (ε : ℝ) : AEStronglyMeasurable (fun u : 𝕜 => G ((ε : 𝕜) * u) * (gr u : ℂ)) μ := by
  have := gr_cont (𝕜 := 𝕜)
  exact (by fun_prop : Continuous fun u : 𝕜 => G ((ε : 𝕜) * u) * (gr u : ℂ)).aestronglyMeasurable

theorem lim (hs : GaussianIsSchwartz) (h : IsSelfDualMeasure μ) (G : 𝕜 → ℂ) (B : ℝ) (M : ℕ) (hG : Continuous G) (hB : ∀ s, ‖G s‖ ≤ B * (1 + ‖s‖) ^ M) :
    Tendsto (fun ε : ℝ => ∫ s, G s * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s)) ∂μ) (𝓝[>] 0) (𝓝 (G 0)) := by
  haveI := h.1
  have e : (fun ε : ℝ => ∫ u, G ((ε : 𝕜) * u) * (gr u : ℂ) ∂μ) =ᶠ[𝓝[>] 0] fun ε : ℝ => ∫ s, G s * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s)) ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_mul_rescaled_gaussian μ G ε hε).symm
  refine Tendsto.congr' e ?_
  have hl : G 0 = ∫ u, G 0 * (gr u : ℂ) ∂μ := by rw [integral_const_mul, int1 μ h, mul_one]
  rw [hl]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε => meas μ G hG ε) ?_ (dom μ hs B M) (Eventually.of_forall fun u => ?_)
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    exact Eventually.of_forall fun u => bd G B M hB ε hε.1 hε.2 u
  · refine Tendsto.mul_const _ ?_
    have hc : Continuous fun ε : ℝ => G ((ε : 𝕜) * u) := by fun_prop
    have := hc.tendsto 0
    simp only [RCLike.ofReal_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

theorem norm_integral_mul_scaled_gaussian_le (hs : GaussianIsSchwartz) (h : IsSelfDualMeasure μ) (G : 𝕜 → ℂ) (B : ℝ) (hB : ∀ s, ‖G s‖ ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ‖∫ s, G s * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s)) ∂μ‖ ≤ B := by
  haveI := h.1
  rw [integral_mul_rescaled_gaussian μ G ε hε]
  have i := dom μ hs B 0
  simp only [pow_zero, mul_one] at i
  refine (norm_integral_le_of_norm_le i (Eventually.of_forall fun u => ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gr_pos u).le]
    exact mul_le_mul_of_nonneg_right (hB _) (gr_pos u).le
  · rw [integral_const_mul]; unfold gr; rw [h.2, mul_one]

theorem main : ModulusCharacterKernelRules → St_sc → GaussianIsSchwartz → WeightedGaussianFourier → GaussianApproximateIdentity := fun _ _ hs hgf 𝕜 _ _ _ μ h =>
  ⟨fun ε s hε => first μ hgf h ε s hε, fun G B M hG hB => ⟨lim μ hs h G B M hG hB, fun hM ε hε => norm_integral_mul_scaled_gaussian_le μ hs h G B (fun s => by simpa [hM] using hB s) ε hε⟩⟩

end GeneralLinearForms.Proofs₂.SchwartzApproximateIdentity
