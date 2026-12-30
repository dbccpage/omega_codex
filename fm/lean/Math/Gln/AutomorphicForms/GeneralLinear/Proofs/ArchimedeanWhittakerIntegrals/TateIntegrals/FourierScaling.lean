import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open MeasureTheory Set SchwartzMap Complex GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateFourierScaling

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem me (a : 𝕜) (ha : a ≠ 0) : MeasurableEmbedding (a * · : 𝕜 → 𝕜) :=
  (Homeomorph.mulLeft₀ a ha).measurableEmbedding

theorem inv_modulus_nonneg (a : 𝕜) : 0 ≤ (md a)⁻¹ := by unfold md; positivity

theorem modulus_ne_zero₄ (a : 𝕜) (ha : a ≠ 0) : md a ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 ha)

theorem sc_int (μ : Measure 𝕜) (a : 𝕜) (ha : a ≠ 0) (hs : μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) (g : 𝕜 → ℂ) :
    ∫ x, g (a * x) ∂μ = ((md a)⁻¹ : ℝ) • ∫ x, g x ∂μ := by
  rw [← (me a ha).integral_map, hs, integral_smul_measure, ENNReal.toReal_ofReal (inv_modulus_nonneg a)]

theorem integrable_comp_mul_of_map_eq (μ : Measure 𝕜) (a : 𝕜) (ha : a ≠ 0) (hs : μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) (g : 𝕜 → ℂ)
    (hg : Integrable g μ) : Integrable (fun x => g (a * x)) μ := by
  have := hg.smul_measure (c := ENNReal.ofReal (md a)⁻¹) ENNReal.ofReal_ne_top
  rw [← hs] at this
  exact (me a ha).integrable_map_iff.1 this

theorem addChar_norm_eq_one (x : 𝕜) : ‖ek x‖ = 1 := by
  have : 2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ) = ((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [ek, this, norm_exp_ofReal_mul_I]

theorem addChar_continuous_field : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp RCLike.continuous_re))

theorem main : St_sc → TateIntegralSymmetry := by
  intro h 𝕜 _ _ _ μ hμ Φ Φ' v hv
  have hs := h 𝕜 μ hμ v hv
  have hm : (md v : ℂ) ≠ 0 := by exact_mod_cast modulus_ne_zero₄ v hv
  have c1 : ∀ w, F1 μ Φ (w / v) = md v * ∫ x, Φ (x * v) * ek (x * w) ∂μ := by
    intro w
    have := sc_int μ v hv hs (fun x => Φ x * ek (x * (w / v)))
    have e : ∀ x : 𝕜, x * v * (w / v) = x * w := by intro x; field_simp
    simp only [mul_comm v, e] at this
    rw [this, F1, real_smul]; push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  have c2 : ∫ u, Φ' (u * v) * F1 μ Φ u ∂μ = ∫ w, Φ' w * ∫ x, Φ (x * v) * ek (x * w) ∂μ ∂μ := by
    have := sc_int μ v hv hs (fun w => Φ' w * F1 μ Φ (w / v))
    have e : ∀ x : 𝕜, x * v / v = x := by intro x; field_simp
    simp only [mul_comm v, e] at this
    rw [this, real_smul, ← integral_const_mul]
    congr 1; funext w
    rw [c1]; push_cast
    rw [mul_left_comm, mul_left_comm _ (md v : ℂ), ← mul_assoc, ← mul_assoc, mul_assoc (Φ' w), mul_inv_cancel₀ hm, mul_one]
  rw [c2]
  have hi : Integrable (Function.uncurry fun u x : 𝕜 => Φ (u * v) * Φ' x * ek (x * u)) (μ.prod μ) := by
    have h1 : Integrable (fun u => Φ (u * v)) μ := by
      simpa only [mul_comm v] using integrable_comp_mul_of_map_eq μ v hv hs Φ Φ.integrable
    have h2 := h1.mul_prod (ν := μ) (Φ'.integrable (μ := μ))
    refine h2.mul_bdd (c := 1) ?_ ?_
    · exact (addChar_continuous_field.comp (continuous_snd.mul continuous_fst)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => (addChar_norm_eq_one _).le
  have h3 := integral_integral_swap hi
  simp only [F1, ← integral_const_mul]
  calc _ = ∫ u, ∫ x, Φ (u * v) * Φ' x * ek (x * u) ∂μ ∂μ := by simp only [mul_assoc]
    _ = _ := h3
    _ = _ := by
      congr 1; funext x; congr 1; funext u
      rw [mul_comm x u]; ring

end GeneralLinearForms.Proofs₂.TateFourierScaling
