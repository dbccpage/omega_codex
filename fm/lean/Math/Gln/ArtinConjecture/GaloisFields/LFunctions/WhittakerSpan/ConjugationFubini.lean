import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerSpan.AveragingFormula
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z Topology
noncomputable section
namespace ArtinGaloisProofs.ZetaIntegralSpan₂
variable {x : LF} {n : ℕ}

theorem fubini_conj (μ : Measure (x.G n)) [μ.IsHaarMeasure] (J : Subgroup (x.G n)) (ν : Measure J)
    [IsProbabilityMeasure ν] (P w d : x.G n → ℂ) (E : x.G n → x.G n) (h : x.G n)
    (hP : Continuous P) (hw : Continuous w) (hd : Continuous d) (hE : Continuous E)
    (hPJ : ∀ j ∈ J, ∀ g, P (j⁻¹ * g * j) = P g) (hwJ : ∀ j ∈ J, ∀ y, w (y * j) = w y)
    (hdc : ∀ c g, d (c * g * c⁻¹) = d g) (hEc : ∀ c g, E (c * g * c⁻¹) = c * E g * c⁻¹)
    (hQ : Integrable (fun g => P (h⁻¹ * g * h) * w (E g * h) * d g) μ) :
    Integrable (Function.uncurry fun g (j : J) => P g * w (h * (j : x.G n)⁻¹ * E g) * d g) (μ.prod ν) ∧
    ∫ g, ∫ j, P g * w (h * (j : x.G n)⁻¹ * E g) * d g ∂ν ∂μ = ∫ g, P (h⁻¹ * g * h) * w (E g * h) * d g ∂μ := by
  set Q := fun g => P (h⁻¹ * g * h) * w (E g * h) * d g with hQd
  have key : ∀ g (j : J), P g * w (h * (j : x.G n)⁻¹ * E g) * d g =
      Q ((h * (j : x.G n)⁻¹) * g * (h * (j : x.G n)⁻¹)⁻¹) := fun g j => by
    simp only [hQd, hEc, hdc]
    rw [show h⁻¹ * (h * (j : x.G n)⁻¹ * g * (h * (j : x.G n)⁻¹)⁻¹) * h = (j : x.G n)⁻¹ * g * j by group,
      hPJ j j.2, show h * (j : x.G n)⁻¹ * E g * (h * (j : x.G n)⁻¹)⁻¹ * h = (h * (j : x.G n)⁻¹ * E g) * j by group,
      hwJ j j.2]
  have hcont : Continuous (Function.uncurry fun g (j : J) => P g * w (h * (j : x.G n)⁻¹ * E g) * d g) :=
    ((hP.comp continuous_fst).mul (hw.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_snd).inv).mul (hE.comp continuous_fst)))).mul (hd.comp continuous_fst)
  have hslice : ∀ j : J, Integrable (fun g => P g * w (h * (j : x.G n)⁻¹ * E g) * d g) μ := fun j => by
    simp_rw [key]
    exact integrable_conj μ hQ _
  have hnorm : ∀ j : J, ∫ g, ‖P g * w (h * (j : x.G n)⁻¹ * E g) * d g‖ ∂μ = ∫ g, ‖Q g‖ ∂μ := fun j => by
    simp_rw [key]
    exact integral_conj μ _ (fun g => ‖Q g‖)
  have hint : Integrable (Function.uncurry fun g (j : J) => P g * w (h * (j : x.G n)⁻¹ * E g) * d g) (μ.prod ν) := by
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
    simp_rw [Function.uncurry_apply_pair, hnorm]
    exact integrable_const _
  refine ⟨hint, ?_⟩
  rw [integral_integral_swap hint]
  have : ∀ j : J, ∫ g, P g * w (h * (j : x.G n)⁻¹ * E g) * d g ∂μ = ∫ g, Q g ∂μ := fun j => by
    simp_rw [key]
    exact integral_conj μ _ Q
  simp_rw [this]
  simp

end ArtinGaloisProofs.ZetaIntegralSpan₂
