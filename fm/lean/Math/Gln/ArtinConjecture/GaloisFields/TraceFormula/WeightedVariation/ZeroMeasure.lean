import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.SumOverSlices
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.Vanishing
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.FiniteWeightInequalities
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

variable {k : Fld} [NumberField k] [IsCMField k]

theorem sobolev_mono_order {r : ℕ} (Zf : Fix k r) {j j' : ℕ} {B : ℝ} {w : RamanujanSelberg.G k r → ℂ} (hj : j ≤ j') (h : Zf.Sob j' B w) :
    Zf.Sob j B w := fun l hl =>
  let h' := h l (hl.trans hj)
  ⟨h'.1, h'.2.1, fun hlt => h'.2.2 (lt_of_lt_of_le hlt hj)⟩

theorem total_variation_le {r : ℕ} (Zf : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (V : ℝ)
    (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ) (hSM : Zf.IsWhittakerSpectralMeasure Sg w ν d)
    (hex : ∃ ν₀ d₀, Zf.IsWhittakerSpectralMeasure Sg w ν₀ d₀ ∧ ν₀ Set.univ ≤ ENNReal.ofReal V)
    (huniq : ∀ ν d ν' d', Zf.IsWhittakerSpectralMeasure Sg w ν d → Zf.IsWhittakerSpectralMeasure Sg w ν' d' → ∀ F : ArtinGalois.Pair.Dat k → ℂ, Measurable F →
      (∃ M, ∀ x, ‖F x‖ ≤ M) → ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν') :
    ∫⁻ x, (‖d x‖₊ : ℝ≥0∞) ∂ν ≤ ENNReal.ofReal V := by
  obtain ⟨ν₀, d₀, h0, hb⟩ := hex
  have hmd : Measurable d := hSM.2.1
  haveI : IsFiniteMeasure ν := hSM.1
  haveI : IsFiniteMeasure ν₀ := h0.1
  have hFm : Measurable fun x => tf (m := 0) 1 (d x) := by
    have h2 : Measurable fun x => starRingEnd ℂ (d x) := Complex.continuous_conj.measurable.comp hmd
    have h3 : Measurable fun x => ((‖d x‖ : ℝ) : ℂ) := Complex.measurable_ofReal.comp hmd.norm
    exact measurable_const.mul (h2.div h3)
  have h1 := huniq ν d ν₀ d₀ hSM h0 (fun x => tf (m := 0) 1 (d x)) hFm ⟨1, fun x => norm_truncatedTestFunction _ _ zero_le_one⟩
  simp only [truncatedTestFunction_mul, one_mul, integral_ofReal] at h1
  have hint : Integrable (fun x => ‖d x‖) ν :=
    Integrable.of_bound hmd.norm.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hSM.2.2.1 x)
  have e1 : ∫⁻ x, (‖d x‖₊ : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ x, ‖d x‖ ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => norm_nonneg _)]
    exact lintegral_congr fun x => (ofReal_norm (d x)).symm
  rw [e1]
  calc ENNReal.ofReal (∫ x, ‖d x‖ ∂ν) ≤ ‖((∫ x, ‖d x‖ ∂ν : ℝ) : ℂ)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real]; exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
    _ = ‖∫ x, tf (m := 0) 1 (d x) * d₀ x ∂ν₀‖ₑ := by rw [← h1, integral_complex_ofReal]
    _ ≤ ∫⁻ x, ‖tf (m := 0) 1 (d x) * d₀ x‖ₑ ∂ν₀ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ _x, 1 ∂ν₀ := by
        refine lintegral_mono fun x => ?_
        rw [enorm_mul, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        refine ENNReal.ofReal_le_one.mpr ?_
        calc ‖tf (m := 0) 1 (d x)‖ * ‖d₀ x‖ ≤ 1 * 1 :=
              mul_le_mul (norm_truncatedTestFunction _ _ zero_le_one) (h0.2.2.1 x) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = ν₀ Set.univ := by simp
    _ ≤ _ := hb

theorem ae_zero_of_zero {r : ℕ} (Zf : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k))
    (d : ArtinGalois.Pair.Dat k → ℂ) (hSM : Zf.IsWhittakerSpectralMeasure Sg 0 ν d)
    (huniq : ∀ ν d ν' d', Zf.IsWhittakerSpectralMeasure Sg 0 ν d → Zf.IsWhittakerSpectralMeasure Sg 0 ν' d' → ∀ F : ArtinGalois.Pair.Dat k → ℂ, Measurable F →
      (∃ M, ∀ x, ‖F x‖ ≤ M) → ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν') :
    ∀ᵐ x ∂ν, d x = 0 := by
  have hz : Zf.IsWhittakerSpectralMeasure Sg 0 (0 : Measure (ArtinGalois.Pair.Dat k)) 0 := by
    refine ⟨inferInstance, measurable_const, fun _ => by simp, by simp, fun l _ => ⟨integrable_zero_measure, ?_⟩⟩
    rw [hecke_fold_zero]
    simp [Fix.WhittakerCoefficientAt]
  have h := total_variation_le Zf Sg 0 0 ν d hSM ⟨0, 0, hz, by simp⟩ huniq
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff (hSM.2.1.nnnorm.coe_nnreal_ennreal)] at h
  filter_upwards [h] with x hx
  simpa using hx

end ArtinGaloisProofs.a12_l4n
