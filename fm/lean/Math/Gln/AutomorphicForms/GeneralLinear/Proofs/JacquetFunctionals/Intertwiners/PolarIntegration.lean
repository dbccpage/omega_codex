import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwiners.Homogeneity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.ShearSubstitution

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem int_sc (μ : Measure 𝕜) (hsc : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) {a : 𝕜} (ha : a ≠ 0) (g : 𝕜 → ℂ) :
    ∫ t, g (a * t) ∂μ = ((md a : ℝ) : ℂ)⁻¹ * ∫ t, g t ∂μ := by
  have h1 := (Homeomorph.mulLeft₀ a ha).measurableEmbedding.integral_map (μ := μ) g
  have h2 : (⇑(Homeomorph.mulLeft₀ a ha) : 𝕜 → 𝕜) = (a * ·) := rfl
  rw [h2, hsc a ha, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (modulus_unit_pos ha).le)] at h1
  rw [← h1, Complex.real_smul]; push_cast; rfl

theorem rho_sc (μ : Measure 𝕜) (hsc : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) (ρ : ℝ → ℝ)
    (h1 : UnitsIntegral μ (fun a : 𝕜ˣ => (ρ ‖a.val‖ : ℂ)) = 1) (r : ℝ) (hr : 0 < r) : ∫ t : 𝕜, (ρ (‖t‖ * r) : ℂ) / md t ∂μ = 1 := by
  have e1 : ∫ t : 𝕜, (ρ ‖t‖ : ℂ) / md t ∂μ = 1 := by
    rw [← h1]; unfold UnitsIntegral; congr 1; funext t
    by_cases h : t = 0
    · subst h; simp [md0]
    · simp [h]
  have ha : (r : 𝕜) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ((md (r : 𝕜) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modulus_unit_pos ha).ne'
  have e2 := int_sc μ hsc ha (fun t => (ρ ‖t‖ : ℂ) / md t)
  rw [e1, mul_one] at e2
  have e3 : ∀ t : 𝕜, (ρ (‖t‖ * r) : ℂ) / md t = ((md (r : 𝕜) : ℝ) : ℂ) * ((ρ ‖(r : 𝕜) * t‖ : ℂ) / md ((r : 𝕜) * t)) := by
    intro t
    rw [modulus_mul₁₀, norm_mul, RCLike.norm_ofReal, abs_of_pos hr, mul_comm r]
    push_cast; field_simp
  simp_rw [e3]
  rw [integral_const_mul, e2, mul_inv_cancel₀ hm]

theorem polar (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (hsc : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) (χ : CharacterEntry)
    (hσ : 0 < χ.2.re) (H : 𝕜 × 𝕜 → ℂ) (hH : IsSmoothAnnulusCutoff H) (φ : 𝕜 → ℂ) (ρ : ℝ → ℝ) (hρ : UnitsIntegral μ (fun a : 𝕜ˣ => (ρ ‖a.val‖ : ℂ)) = 1)
    (hom : ∀ (t : 𝕜ˣ) (y : 𝕜), H (t.val, t.val * y) = (ch χ t)⁻¹ * ((md t.val : ℝ) : ℂ)⁻¹ * φ y * (ρ (‖t.val‖ * √(ss ((1 : 𝕜), y))) : ℂ)) :
    Integrable φ μ ∧ ∫ t, (∫ y, H (t, y) ∂μ) * Kf χ t ∂μ = ∫ y, φ y ∂μ := by
  set F : 𝕜 × 𝕜 → ℂ := fun p => H (p.2, p.1) * Kf χ p.2 with hFd
  obtain ⟨K, k0, hK⟩ := bbd H hH.1.continuous (fun v hv => (hH.2 v hv).2)
  have hF : Integrable F (μ.prod μ) := by
    have hd := Integrable.mul_prod ((integrable_fibre_majorant μ).const_mul K)
      (maj μ ((2 : ℝ) ^ dd 𝕜) (χ.2.re - 1) (-2) 1 0 (by positivity) (by linarith) (by norm_num))
    refine hd.mono' (((hH.1.continuous.measurable.comp measurable_swap).mul ((Kf_meas χ).comp measurable_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    obtain ⟨y, t⟩ := p
    show ‖H (t, y) * Kf χ t‖ ≤ K * bb y * (if md t ≤ 2 ^ dd 𝕜 then 1 * md t ^ (χ.2.re - 1) else 0 * md t ^ (-2 : ℝ))
    have hb : 0 ≤ K * bb y := (norm_nonneg _).trans (hK t y)
    have hr : 0 ≤ K * bb y * (if md t ≤ 2 ^ dd 𝕜 then 1 * md t ^ (χ.2.re - 1) else 0 * md t ^ (-2 : ℝ)) := by
      refine mul_nonneg hb ?_
      split_ifs
      · rw [one_mul]; exact Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _
      · simp
    by_cases ht : t = 0
    · subst ht; simpa [Kf_zero] using hr
    by_cases h0 : H (t, y) = 0
    · simpa [h0] using hr
    have h2 : ‖t‖ ≤ 2 := by
      by_contra hc
      have := four_lt_ss_of_two_lt_norm_fst (y := y) (not_le.1 hc)
      linarith [(hH.2 _ h0).2]
    rw [if_pos ((modulus_le_pow_iff_norm_le (by norm_num)).2 h2), norm_mul, Kf_norm χ ht, one_mul]
    exact mul_le_mul_of_nonneg_right (hK t y) (Real.rpow_nonneg (modulus_unit_pos ht).le _)
  have h0 : ∀ᵐ z ∂μ, (fun z : 𝕜 => z) z ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : 𝕜))] with t ht
    simpa using ht
  have s := GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep.mp_int (GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep.shear μ hsc μ (fun z => z) measurable_id h0) F hF
  have hd : Measurable (fun p : 𝕜 × 𝕜 => ENNReal.ofReal (md p.2)) := (continuous_modulus₇.measurable.comp measurable_snd).ennreal_ofReal
  have hl : ∀ᵐ p ∂(μ.prod μ), ENNReal.ofReal (md (p : 𝕜 × 𝕜).2) < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : ∀ p : 𝕜 × 𝕜, (ENNReal.ofReal (md p.2)).toReal • F (p.2 * p.1, p.2) =
      φ p.1 * ((ρ (‖p.2‖ * √(ss ((1 : 𝕜), p.1))) : ℂ) / md p.2) := by
    rintro ⟨y, t⟩
    rw [ENNReal.toReal_ofReal (by unfold md; positivity), Complex.real_smul]
    by_cases ht : t = 0
    · subst ht; simp [md0]
    have hm : ((md t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modulus_unit_pos ht).ne'
    have e1 := hom (Units.mk0 t ht) y
    have e2 := additiveKernel_eq_character_div_modulus χ (Units.mk0 t ht)
    have e3 := archimedeanChar_ne_zero χ (Units.mk0 t ht)
    simp only [Units.val_mk0] at e1 e2
    simp only [hFd, e1, e2]
    field_simp
  have s1 := (integrable_withDensity_iff_integrable_smul' hd hl).1 s.1
  have s2 := s.2
  rw [integral_withDensity_eq_integral_toReal_smul hd hl] at s2
  simp only [e] at s1 s2
  have inner : ∀ y : 𝕜, ∫ t : 𝕜, φ y * ((ρ (‖t‖ * √(ss ((1 : 𝕜), y))) : ℂ) / md t) ∂μ = φ y := fun y => by
    rw [integral_const_mul, rho_sc μ hsc ρ hρ _ (Real.sqrt_pos.2 (ss1_pos y)), mul_one]
  constructor
  · have := s1.integral_prod_left
    simpa only [inner] using this
  · rw [integral_prod _ s1] at s2
    simp only [inner] at s2
    rw [s2, integral_prod_symm _ hF]
    congr 1; funext t
    rw [← integral_mul_const]

end GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral
