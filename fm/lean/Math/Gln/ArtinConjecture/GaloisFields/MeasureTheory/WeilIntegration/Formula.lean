import Gln.ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.CutoffFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology Pointwise Filter MeasureTheory
open scoped ENNReal NNReal

namespace ArtinGaloisProofs.a12_weil

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem weil_lintegral (H : Subgroup G) (μ : Measure G) (ν : Measure H) (hH : IsClosed (H : Set G))
    (hμ : μ.IsHaarMeasure) (hν : ν.IsHaarMeasure) (hνi : ν.IsInvInvariant)
    (β : G → ℝ) (hβ : Continuous β) (hβ1 : ∀ g, ∫⁻ h : H, ENNReal.ofReal (β (h * g)) ∂ν = 1)
    (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂μ = ∫⁻ g, ENNReal.ofReal (β g) * ∫⁻ h : H, f (h * g) ∂ν ∂μ := by
  have : SigmaCompactSpace H := hH.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have hb : Measurable fun g => ENNReal.ofReal (β g) := hβ.measurable.ennreal_ofReal
  have hm1 : Measurable fun p : G × H => ENNReal.ofReal (β p.1) * f ((p.2 : G) * p.1) :=
    (hb.comp measurable_fst).mul (hf.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst))
  have hm2 : Measurable fun p : G × H => ENNReal.ofReal (β ((p.2 : G)⁻¹ * p.1)) * f p.1 :=
    (hb.comp ((measurable_subtype_coe.comp measurable_snd).inv.mul measurable_fst)).mul
      (hf.comp measurable_fst)
  have hinv : ∀ g, ∫⁻ h : H, ENNReal.ofReal (β ((h : G)⁻¹ * g)) ∂ν = 1 := by
    intro g
    rw [← hβ1 g, ← lintegral_inv_eq_self (fun h : H => ENNReal.ofReal (β (h * g)))]
    simp
  symm
  calc ∫⁻ g, ENNReal.ofReal (β g) * ∫⁻ h : H, f (h * g) ∂ν ∂μ
      = ∫⁻ g, ∫⁻ h : H, ENNReal.ofReal (β g) * f (h * g) ∂ν ∂μ := by
        refine lintegral_congr fun g => ?_
        exact (lintegral_const_mul (ENNReal.ofReal (β g)) (f := fun h : H => f ((h : G) * g))
          (hf.comp (measurable_subtype_coe.mul_const g))).symm
    _ = ∫⁻ h : H, ∫⁻ g, ENNReal.ofReal (β g) * f (h * g) ∂μ ∂ν :=
        lintegral_lintegral_swap hm1.aemeasurable
    _ = ∫⁻ h : H, ∫⁻ g, ENNReal.ofReal (β ((h : G)⁻¹ * g)) * f g ∂μ ∂ν := by
        refine lintegral_congr fun h => ?_
        rw [← lintegral_mul_left_eq_self
          (fun g => ENNReal.ofReal (β ((h : G)⁻¹ * g)) * f g) (h : G)]
        simp
    _ = ∫⁻ g, ∫⁻ h : H, ENNReal.ofReal (β ((h : G)⁻¹ * g)) * f g ∂ν ∂μ :=
        (lintegral_lintegral_swap hm2.aemeasurable).symm
    _ = ∫⁻ g, f g ∂μ := by
        refine lintegral_congr fun g => ?_
        rw [lintegral_mul_const (f g) (f := fun h : H => ENNReal.ofReal (β ((h : G)⁻¹ * g)))
          (hb.comp ((measurable_subtype_coe.inv).mul_const g)), hinv, one_mul]

theorem weil_integral (H : Subgroup G) (μ : Measure G) (ν : Measure H) (hH : IsClosed (H : Set G))
    (hμ : μ.IsHaarMeasure) (hν : ν.IsHaarMeasure) (hνi : ν.IsInvInvariant)
    (β : G → ℝ) (hβ : Continuous β) (hβ0 : ∀ g, 0 ≤ β g)
    (hβ1 : ∀ g, ∫⁻ h : H, ENNReal.ofReal (β (h * g)) ∂ν = 1)
    (f : G → ℂ) (hf : Integrable f μ) :
    Integrable (fun g => (β g : ℂ) * ∫ h : H, f (h * g) ∂ν) μ ∧
      ∫ g, f g ∂μ = ∫ g, (β g : ℂ) * ∫ h : H, f (h * g) ∂ν ∂μ := by
  have : SigmaCompactSpace H := hH.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let w : G → ℝ≥0 := fun g => (β g).toNNReal
  have hw : Measurable w := hβ.measurable.real_toNNReal
  let m : Measure (G × H) := (μ.withDensity fun g => (w g : ℝ≥0∞)).prod ν
  let T : G × H → G := fun p => (p.2 : G) * p.1
  have hT : Measurable T := (measurable_subtype_coe.comp measurable_snd).mul measurable_fst
  have hmap : Measure.map T m = μ := by
    ext A hA
    rw [Measure.map_apply hT hA]
    have hi : Measurable (A.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hA
    calc m (T ⁻¹' A) = ∫⁻ p, A.indicator 1 (T p) ∂m := by
          rw [← lintegral_indicator_one (hT hA)]; rfl
      _ = ∫⁻ g, ∫⁻ h : H, A.indicator 1 ((h : G) * g) ∂ν ∂(μ.withDensity fun g => (w g : ℝ≥0∞)) :=
          lintegral_prod _ (hi.comp hT).aemeasurable
      _ = ∫⁻ g, ENNReal.ofReal (β g) * ∫⁻ h : H, A.indicator 1 ((h : G) * g) ∂ν ∂μ := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hw.coe_nnreal_ennreal
            (g := fun x => ∫⁻ y : H, A.indicator 1 ((y : G) * x) ∂ν)
            (by exact (hi.comp hT).lintegral_prod_right')]
          rfl
      _ = ∫⁻ g, A.indicator 1 g ∂μ :=
          (weil_lintegral H μ ν hH hμ hν hνi β hβ hβ1 _ hi).symm
      _ = μ A := lintegral_indicator_one hA
  have hfm : AEStronglyMeasurable f (Measure.map T m) := hmap ▸ hf.aestronglyMeasurable
  have hint : Integrable (f ∘ T) m :=
    (integrable_map_measure hfm hT.aemeasurable).mp (hmap ▸ hf)
  have hsm : ∀ g, w g • ∫ h : H, f (h * g) ∂ν = (β g : ℂ) * ∫ h : H, f (h * g) ∂ν := by
    intro g
    rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ (hβ0 g)]
  constructor
  · have := (integrable_withDensity_iff_integrable_smul hw).mp hint.integral_prod_left
    exact this.congr (Eventually.of_forall fun g => hsm g)
  · calc ∫ g, f g ∂μ = ∫ p, f (T p) ∂m := by
          rw [← integral_map hT.aemeasurable hfm, hmap]
      _ = ∫ g, ∫ h : H, f (h * g) ∂ν ∂(μ.withDensity fun g => (w g : ℝ≥0∞)) :=
          integral_prod _ hint
      _ = ∫ g, w g • ∫ h : H, f (h * g) ∂ν ∂μ :=
          integral_withDensity_eq_integral_smul hw _
      _ = ∫ g, (β g : ℂ) * ∫ h : H, f (h * g) ∂ν ∂μ := by simp only [hsm]

end ArtinGaloisProofs.a12_weil
