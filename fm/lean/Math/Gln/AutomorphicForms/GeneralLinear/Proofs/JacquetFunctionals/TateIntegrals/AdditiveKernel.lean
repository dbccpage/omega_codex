import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.IntertwiningConstant.Cancellation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.OneVariableTransform
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RadialIntegrand

open Filter Complex MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateConditionalConvergence
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant

variable {𝕜 : Type} [RCLike 𝕜]

def Kf (x : CharacterEntry) (t : 𝕜) : ℂ := (cc t / ‖t‖) ^ x.1 * exp (x.2 * Real.log (md t)) / md t

lemma dpos : 0 < dd 𝕜 := Module.finrank_pos
lemma md0 : md (0 : 𝕜) = 0 := by simp [md, (dpos (𝕜 := 𝕜)).ne']
lemma modulus_unit_pos {t : 𝕜} (h : t ≠ 0) : 0 < md t := pow_pos (norm_pos_iff.2 h) _
lemma modulus_mul₁₀ (a b : 𝕜) : md (a * b) = md a * md b := by simp [md, mul_pow]

lemma K_eq (Φ : 𝕜 → ℂ) (x : CharacterEntry) (t : 𝕜) :
    (if h : t = 0 then 0 else (fun u : 𝕜ˣ => Φ u.val * ch x u) (Units.mk0 t h)) / md t = Φ t * Kf x t := by
  by_cases h : t = 0
  · subst h; simp [Kf, md0]
  · simp only [h, dite_false, Kf, ch, Units.val_mk0]; ring

lemma additiveKernel_eq_character_div_modulus (x : CharacterEntry) (e : 𝕜ˣ) : Kf x e.val = ch x e / md e.val := rfl

lemma Kf_zero (x : CharacterEntry) : Kf x (0 : 𝕜) = 0 := by simp [Kf, md0]

lemma Kf_mul (x : CharacterEntry) (a b : 𝕜) : Kf x (a * b) = Kf x a * Kf x b := by
  by_cases ha : a = 0
  · subst ha; simp [Kf_zero]
  by_cases hb : b = 0
  · subst hb; simp [Kf_zero]
  have := archimedeanChar_mul x (Units.mk0 a ha) (Units.mk0 b hb)
  have e1 := additiveKernel_eq_character_div_modulus x (Units.mk0 a ha * Units.mk0 b hb)
  have e2 := additiveKernel_eq_character_div_modulus x (Units.mk0 a ha)
  have e3 := additiveKernel_eq_character_div_modulus x (Units.mk0 b hb)
  simp only [Units.val_mul, Units.val_mk0] at e1 e2 e3
  rw [e1, e2, e3, this, modulus_mul₁₀]; push_cast; ring

lemma cc_norm (t : 𝕜) : ‖cc t‖ = ‖t‖ := by
  unfold cc
  rw [Complex.norm_add_mul_I, ← RCLike.sqrt_normSq_eq_norm, RCLike.normSq_apply]
  congr 1; ring

lemma Kf_norm (x : CharacterEntry) {t : 𝕜} (h : t ≠ 0) : ‖Kf x t‖ = md t ^ (x.2.re - 1) := by
  have hm := modulus_unit_pos h
  unfold Kf
  rw [norm_div, norm_mul, norm_zpow, norm_div, cc_norm, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h), one_zpow,
    one_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hm.le, Real.rpow_sub_one hm.ne', Real.rpow_def_of_pos hm]
  congr 2
  simp [mul_comm]

lemma cc_cont : Continuous (cc : 𝕜 → ℂ) := by
  unfold cc
  exact (continuous_ofReal.comp RCLike.continuous_re).add ((continuous_ofReal.comp RCLike.continuous_im).mul continuous_const)

lemma continuous_modulus₇ : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

lemma Kf_meas [MeasurableSpace 𝕜] [BorelSpace 𝕜] (x : CharacterEntry) : Measurable (Kf x : 𝕜 → ℂ) := by
  have h1 : Measurable (cc : 𝕜 → ℂ) := cc_cont.measurable
  have h2 : Measurable (md : 𝕜 → ℝ) := continuous_modulus₇.measurable
  unfold Kf
  refine Measurable.div (Measurable.mul ?_ ?_) (by fun_prop)
  · exact Measurable.pow_const (h1.div (by fun_prop)) _
  · fun_prop

attribute [local instance] GeneralLinearForms.Proofs₂.OneVariableFourierTransform.innerProductStructure in
lemma Kf_diff (x : CharacterEntry) {t : 𝕜} (h : t ≠ 0) : DifferentiableAt ℝ (Kf x : 𝕜 → ℂ) t := by
  have h1 : DifferentiableAt ℝ (cc : 𝕜 → ℂ) t := by
    have : (cc : 𝕜 → ℂ) = fun t => Complex.ofRealCLM (RCLike.reCLM t) + Complex.ofRealCLM (RCLike.imCLM t) * I := rfl
    rw [this]; fun_prop
  have h2 : DifferentiableAt ℝ (fun t : 𝕜 => ‖t‖) t := (differentiableAt_id).norm ℝ h
  have h3 : DifferentiableAt ℝ (md : 𝕜 → ℝ) t := by unfold md; exact h2.pow _
  have c1 : ∀ f : 𝕜 → ℝ, DifferentiableAt ℝ f t → DifferentiableAt ℝ (fun t => (f t : ℂ)) t := fun f hf =>
    Complex.ofRealCLM.differentiableAt.comp t hf
  have hn : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  have hm : ((md t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modulus_unit_pos h).ne'
  have h4 : DifferentiableAt ℝ (fun t : 𝕜 => cc t / ‖t‖) t := by
    simp only [div_eq_mul_inv]; exact h1.fun_mul ((c1 _ h2).fun_inv hn)
  have h5 : DifferentiableAt ℝ (fun t : 𝕜 => (cc t / ‖t‖) ^ x.1) t :=
    DifferentiableAt.comp (g := fun w : ℂ => w ^ x.1) t
      (((differentiableAt_zpow (𝕜 := ℂ) (m := x.1)).2 (Or.inl (div_ne_zero (cc_ne h) hn))).restrictScalars ℝ) h4
  have h6 : DifferentiableAt ℝ (fun t : 𝕜 => exp (x.2 * Real.log (md t))) t :=
    (((c1 _ (h3.log (modulus_unit_pos h).ne')).const_mul x.2)).cexp
  unfold Kf
  simp only [div_eq_mul_inv] at h5 ⊢; exact (h5.fun_mul h6).fun_mul ((c1 _ h3).fun_inv hm)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma zetaIntegral_eq_integral_additiveKernel (μ : Measure 𝕜) (Φ : 𝕜 → ℂ) (x : CharacterEntry) : Z1 μ Φ x = ∫ t, Φ t * Kf x t ∂μ := by
  unfold Z1 UnitsIntegral; simp_rw [K_eq]

lemma integrable_units_iff_integrable_additiveKernel (μ : Measure 𝕜) (Φ : 𝕜 → ℂ) (x : CharacterEntry) :
    IUc μ (fun t => Φ t.val * ch x t) ↔ Integrable (fun t => Φ t * Kf x t) μ := by
  unfold IUc; simp_rw [K_eq]

end GeneralLinearForms.Proofs₂.TateConditionalConvergence
