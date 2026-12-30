import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinTransform.Domination
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Holomorphy.ExponentialIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance GeneralLinearForms.Proofs₂.MellinContinuation GeneralLinearForms.Proofs₂.MellinTransformRecursion

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}
open GeneralLinearForms.Proofs₂.MellinTransformFubini GeneralLinearForms.Proofs₂.CharacterPolarCoordinates Set

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ)
  (hk : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)

include hk in
theorem integrable_gg : Integrable (gg : 𝕜ˣ → ℝ) ν := by
  have hI : Integrable (fun t : 𝕜ˣ => (fun r : ℝ => ((Hh r * r : ℝ) : ℂ)) (md t.val)) ν := by
    rw [← (hk _).1]; unfold IUc
    rw [integrand (fun r : ℝ => ((Hh r * r : ℝ) : ℂ))]
    refine integrable_comp_modulus_of_integrableOn_Ioi μ (fun r : ℝ => ((Hh r * r : ℝ) : ℂ) / r) ?_
    refine IntegrableOn.congr_fun (f := fun r => ((Hh r : ℝ) : ℂ)) (integrableOn_Hh_Ioi.ofReal (𝕜 := ℂ)) (fun r hr => ?_) measurableSet_Ioi
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    push_cast
    field_simp
  have := hI.re
  have e : (gg : 𝕜ˣ → ℝ) = fun x => Hh (md x.val) * md x.val := rfl
  rw [e]
  simpa using this

theorem modulus_unit_pos (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _

theorem continuous_modulus_unit : Continuous (fun t : 𝕜ˣ => md t.val) := by
  unfold md; exact (continuous_norm.comp Units.continuous_val).pow _

theorem norm_character_eq_modulus_rpow (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (x : CharacterEntry) (t : 𝕜ˣ) : ‖ch x t‖ = md t.val ^ x.2.re := (((hch 𝕜).2.2.2.1 x).2.2 t t).2.2.2.2.1
theorem character_eq_mul_exp_log_modulus (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (x : CharacterEntry) (t : 𝕜ˣ) : ch x t = ch (x.1, 0) t * exp (x.2 * Real.log (md t.val)) := (((hch 𝕜).2.2.2.1 x).2.2 t t).2.2.2.2.2
theorem continuous_character₂ (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (x : CharacterEntry) : Continuous (ch x : 𝕜ˣ → ℂ) := ((hch 𝕜).2.2.2.1 x).1

include hk in
theorem L2 (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (w : 𝕜ˣ → ℂ) (hw : Continuous w) (i : ℤ) (s : ℂ) (K : ℝ) (hb : ∀ t, ‖w t‖ * md t.val ^ s.re ≤ K * gg t) :
    Integrable (fun t => w t * ch (i, s) t) ν ∧ ‖∫ t, w t * ch (i, s) t ∂ν‖ ≤ K * ∫ t, gg t ∂ν := by
  have hg := (integrable_gg μ ν hk).const_mul K
  have hb' : ∀ᵐ t ∂ν, ‖w t * ch (i, s) t‖ ≤ K * gg t := ae_of_all _ fun t => by
    rw [norm_mul, norm_character_eq_modulus_rpow hch]; exact hb t
  refine ⟨hg.mono' (hw.mul (continuous_character₂ hch _)).aestronglyMeasurable hb', ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le hg hb'

include hk in
theorem L2r (w : 𝕜ˣ → ℂ) (hw : Continuous w) (σ : ℝ) (K : ℝ) (hb : ∀ t, ‖w t‖ * md t.val ^ σ ≤ K * gg t) :
    Integrable (fun t => ((‖w t‖ * md t.val ^ σ : ℝ) : ℂ)) ν ∧ ‖∫ t, ((‖w t‖ * md t.val ^ σ : ℝ) : ℂ) ∂ν‖ ≤ K * ∫ t, gg t ∂ν := by
  have hg := (integrable_gg μ ν hk).const_mul K
  have hb' : ∀ᵐ t ∂ν, ‖((‖w t‖ * md t.val ^ σ : ℝ) : ℂ)‖ ≤ K * gg t := ae_of_all _ fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (modulus_unit_pos t).le _))]; exact hb t
  have hc : Continuous fun t : 𝕜ˣ => ((‖w t‖ * md t.val ^ σ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hw.norm.mul (continuous_modulus_unit.rpow_const fun t => Or.inl (modulus_unit_pos t).ne'))
  refine ⟨hg.mono' hc.aestronglyMeasurable hb', ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le hg hb'

include hk in
theorem L3 (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (w : 𝕜ˣ → ℂ) (hw : Continuous w) (i : ℤ) (c K : ℝ) (hb1 : ∀ t, ‖w t‖ * md t.val ^ (c + 2) ≤ K * gg t)
    (hb2 : ∀ t, ‖w t‖ * md t.val ^ (c - 2) ≤ K * gg t) (s₁ : ℂ) (hs : s₁.re = c) :
    DifferentiableAt ℂ (fun s => ∫ t, w t * ch (i, s) t ∂ν) s₁ := by
  have hg := (integrable_gg μ ν hk).const_mul (2 * K)
  have hfin : ∫⁻ t, ‖w t * ch (i, (c : ℂ)) t‖ₑ * ENNReal.ofReal (Real.exp (((1 : ℝ) + 1) * |Real.log (md t.val)|)) ∂ν < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun t => ?_) hg.lintegral_lt_top
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, norm_character_eq_modulus_rpow hch]
    simp only [ofReal_re]
    have hp := modulus_unit_pos t
    have e1 : Real.exp (((1 : ℝ) + 1) * |Real.log (md t.val)|) ≤ md t.val ^ (2 : ℝ) + md t.val ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp]
      rcases abs_cases (Real.log (md t.val)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · have : ((1 : ℝ) + 1) * Real.log (md t.val) = Real.log (md t.val) * 2 := by ring
        rw [this]; linarith [Real.exp_pos (Real.log (md t.val) * -2)]
      · have : ((1 : ℝ) + 1) * -Real.log (md t.val) = Real.log (md t.val) * -2 := by ring
        rw [this]; linarith [Real.exp_pos (Real.log (md t.val) * 2)]
    have h1 := hb1 t
    have h2 := hb2 t
    rw [Real.rpow_add hp, ← mul_assoc] at h1
    rw [sub_eq_add_neg, Real.rpow_add hp, ← mul_assoc] at h2
    have h0 : 0 ≤ ‖w t‖ * md t.val ^ c := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp.le _)
    calc ‖w t‖ * md t.val ^ c * Real.exp (((1 : ℝ) + 1) * |Real.log (md t.val)|)
        ≤ ‖w t‖ * md t.val ^ c * (md t.val ^ (2 : ℝ) + md t.val ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left e1 h0
      _ ≤ 2 * K * gg t := by rw [mul_add]; linarith
  have hH := (L_b78.hol ν (fun t => w t * ch (i, (c : ℂ)) t) (fun t => Real.log (md t.val)) 1
    (hw.mul (continuous_character₂ hch _)).aestronglyMeasurable (Real.measurable_log.comp continuous_modulus_unit.measurable) hfin).1
  have ho : IsOpen {s : ℂ | |s.re| < 1} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hm : s₁ - (c : ℂ) ∈ {s : ℂ | |s.re| < 1} := by simp [hs]
  have hd := (hH _ hm).differentiableAt (ho.mem_nhds hm)
  have hd2 := DifferentiableAt.comp s₁ hd (differentiableAt_id.sub_const (c : ℂ))
  have e : (fun s => ∫ t, w t * ch (i, s) t ∂ν) = (fun s => ∫ t, w t * ch (i, (c : ℂ)) t * exp (s * Real.log (md t.val)) ∂ν) ∘ (fun s => id s - (c : ℂ)) := by
    funext s
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show w t * ch (i, s) t = w t * ch (i, (c : ℂ)) t * exp ((id s - (c : ℂ)) * Real.log (md t.val))
    rw [character_eq_mul_exp_log_modulus hch (i, s), character_eq_mul_exp_log_modulus hch (i, (c : ℂ)), mul_assoc, mul_assoc, ← Complex.exp_add]
    simp only [id]
    congr 3
    ring
  rw [e]; exact hd2

end GeneralLinearForms.Proofs₂.MellinTransformConvergence
