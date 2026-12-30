import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.ProductIntegrability

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateIntegralConvergence₂
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation

lemma rad (σ : ℝ) (N : ℕ) (h0 : 0 < σ) (hN : σ < N) :
    IntegrableOn (fun r : ℝ => ((r ^ σ / (1 + r ^ N) : ℝ) : ℂ) / r) (Ioi 0) := by
  have hm : Measurable fun r : ℝ => r ^ σ / (1 + r ^ N) / r := by fun_prop
  have key : ∀ r : ℝ, 0 < r → r ^ σ / (1 + r ^ N) / r = r ^ (σ - 1) / (1 + r ^ N) := fun r hr => by
    rw [Real.rpow_sub_one hr.ne']; field_simp
  have h1 : IntegrableOn (fun r : ℝ => r ^ σ / (1 + r ^ N) / r) (Ioc 0 1) := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := σ - 1) (by linarith))
    refine this.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_))
    have hp : 0 ≤ r ^ (σ - 1) := Real.rpow_nonneg hr.1.le _
    have hq : 1 ≤ 1 + r ^ N := by have := pow_pos hr.1 N; linarith
    rw [key r hr.1, Real.norm_of_nonneg (by positivity)]
    exact div_le_self hp hq
  have h2 : IntegrableOn (fun r : ℝ => r ^ σ / (1 + r ^ N) / r) (Ioi 1) := by
    have := integrableOn_Ioi_rpow_of_lt (a := σ - 1 - N) (by linarith) (zero_lt_one)
    refine this.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_))
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have hp : 0 ≤ r ^ (σ - 1) := Real.rpow_nonneg hr0.le _
    have hq : 0 < r ^ N := pow_pos hr0 N
    rw [key r hr0, Real.norm_of_nonneg (by positivity), Real.rpow_sub hr0 (σ - 1), Real.rpow_natCast]
    gcongr; linarith
  have h3 : IntegrableOn (fun r : ℝ => r ^ σ / (1 + r ^ N) / r) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2
  refine (Integrable.ofReal (𝕜 := ℂ) h3).congr (Eventually.of_forall fun r => ?_)
  simp

variable {𝕜 : Type} [RCLike 𝕜]

lemma chn (hch : ModulusCharacterKernelRules) (x : CharacterEntry) (t : 𝕜ˣ) : ‖ch x t‖ = md t.val ^ x.2.re := (((hch 𝕜).2.2.2.1 x).2.2 t t).2.2.2.2.1

lemma dec (Φ : 𝓢(𝕜, ℂ)) (N : ℕ) : ∃ C : ℝ, ∀ t, ‖Φ t‖ * (1 + md t ^ N) ≤ C := by
  obtain ⟨C0, -, h0⟩ := Φ.decay 0 0
  obtain ⟨C1, -, h1⟩ := Φ.decay (dd 𝕜 * N) 0
  refine ⟨C0 + C1, fun t => ?_⟩
  have a0 := h0 t
  have a1 := h1 t
  rw [norm_iteratedFDeriv_zero] at a0 a1
  rw [pow_mul] at a1
  simp only [pow_zero, one_mul] at a0
  unfold md
  nlinarith

lemma conv (hch : ModulusCharacterKernelRules) (polarization_condition : St_pol) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (Φ : 𝓢(𝕜, ℂ))
    (x : CharacterEntry) (hx : 0 < x.2.re) : IUc μ fun t => Φ t.val * ch x t := by
  obtain ⟨N, hN⟩ := exists_nat_gt x.2.re
  obtain ⟨c, -, hp⟩ := polarization_condition 𝕜 μ hμ
  obtain ⟨C, hC⟩ := dec Φ N
  have h1 := (hp 0 (fun r : ℝ => ((r ^ x.2.re / (1 + r ^ N) : ℝ) : ℂ))).2 (by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.div (fun r hr => (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).continuousWithinAt)
      (by fun_prop) fun r hr => ?_
    have := pow_pos (show (0 : ℝ) < r from hr) N
    positivity) (rad _ N hx hN)
  have hc : Continuous fun t : 𝕜ˣ => Φ t.val * ch x t := (Φ.continuous.comp Units.continuous_val).mul ((hch 𝕜).2.2.2.1 x).1
  have hm : Measurable fun t : 𝕜 => ez (fun t : 𝕜ˣ => Φ t.val * ch x t) t / md t :=
    (measurable_unitsExtendByZero hc).div (Complex.measurable_ofReal.comp modulus_continuous₄.measurable)
  refine (Integrable.const_mul h1 (C : ℂ)).mono hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  by_cases h : t = 0
  · simp [h]
  · rw [dif_neg h, dif_neg h]
    have hmd := md_pos h
    have hp1 : 0 < md t ^ x.2.re := Real.rpow_pos_of_pos hmd _
    have hp2 : 0 < 1 + md t ^ N := by positivity
    simp only [norm_mul, norm_div, chn hch, Units.val_mk0, Complex.norm_real, zero_re, Real.rpow_zero, one_mul]
    rw [Real.norm_of_nonneg hmd.le, Real.norm_of_nonneg hp1.le, Real.norm_of_nonneg hp2.le]
    have hCt := hC t
    have : ‖Φ t‖ ≤ C / (1 + md t ^ N) := by rw [le_div_iff₀ hp2]; exact hCt
    have hCa : C ≤ ‖C‖ := le_abs_self C
    calc ‖Φ t‖ * md t ^ x.2.re / md t ≤ C / (1 + md t ^ N) * md t ^ x.2.re / md t := by gcongr
      _ = C * (md t ^ x.2.re / (1 + md t ^ N) / md t) := by ring
      _ ≤ _ := by gcongr

theorem main : ModulusCharacterKernelRules → St_pol → St_z1 := by
  intro hch polarization_condition 𝕜 _ _ _ μ hμ Φ
  refine ⟨fun x hx => conv hch polarization_condition μ hμ Φ x hx, fun a b ha => ?_⟩
  by_cases hab : a ≤ b
  swap
  · exact ⟨0, fun x h1 h2 => absurd (h1.trans h2) hab⟩
  have ia := conv hch polarization_condition μ hμ Φ ((0 : ℤ), (a : ℂ)) (by simpa using ha)
  have ib := conv hch polarization_condition μ hμ Φ ((0 : ℤ), (b : ℂ)) (by simpa using ha.trans_le hab)
  have ii := ia.norm.add ib.norm
  refine ⟨_, fun x h1 h2 => norm_integral_le_of_norm_le ii (Eventually.of_forall fun t => ?_)⟩
  by_cases h : t = 0
  · simp [h]
  · simp only [dif_neg h, Pi.add_apply]
    have hmd := md_pos h
    simp only [norm_mul, norm_div, chn hch, Units.val_mk0, ofReal_re]
    have : md t ^ x.2.re ≤ md t ^ a + md t ^ b := by
      have pa : 0 < md t ^ a := Real.rpow_pos_of_pos hmd _
      have pb : 0 < md t ^ b := Real.rpow_pos_of_pos hmd _
      rcases le_total (md t) 1 with q | q
      · have := Real.rpow_le_rpow_of_exponent_ge hmd q h1; linarith
      · have := Real.rpow_le_rpow_of_exponent_le q h2; linarith
    rw [← add_div, ← mul_add]
    gcongr

end GeneralLinearForms.Proofs₂.TateIntegralConvergence₂
