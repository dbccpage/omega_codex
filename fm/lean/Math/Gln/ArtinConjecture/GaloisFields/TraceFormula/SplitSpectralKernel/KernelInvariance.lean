import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.LevelIdentity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm)

def sub1 (U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) : Subgroup ((g.Qs v h).x.G r) where
  carrier := {a | splitPlacePoint g v h e a 1 ∈ U}
  mul_mem' {a b} ha hb := by
    show splitPlacePoint g v h e (a * b) 1 ∈ U
    have : splitPlacePoint g v h e (a * b) 1 = splitPlacePoint g v h e a 1 * splitPlacePoint g v h e b 1 := by rw [← splitEmbed_mul, mul_one]
    rw [this]; exact U.mul_mem ha hb
  one_mem' := by show splitPlacePoint g v h e 1 1 ∈ U; rw [splitEmbed_one]; exact U.one_mem
  inv_mem' {a} ha := by
    show splitPlacePoint g v h e a⁻¹ 1 ∈ U
    have : splitPlacePoint g v h e a⁻¹ 1 = (splitPlacePoint g v h e a 1)⁻¹ := by rw [← splitEmbed_inv, inv_one]
    rw [this]; exact U.inv_mem ha

def sub2 (U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) : Subgroup ((g.Qs v h).x.G r) where
  carrier := {a | splitPlacePoint g v h e 1 a ∈ U}
  mul_mem' {a b} ha hb := by
    show splitPlacePoint g v h e 1 (a * b) ∈ U
    have : splitPlacePoint g v h e 1 (a * b) = splitPlacePoint g v h e 1 a * splitPlacePoint g v h e 1 b := by rw [← splitEmbed_mul, mul_one]
    rw [this]; exact U.mul_mem ha hb
  one_mem' := by show splitPlacePoint g v h e 1 1 ∈ U; rw [splitEmbed_one]; exact U.one_mem
  inv_mem' {a} ha := by
    show splitPlacePoint g v h e 1 a⁻¹ ∈ U
    have : splitPlacePoint g v h e 1 a⁻¹ = (splitPlacePoint g v h e 1 a)⁻¹ := by rw [← splitEmbed_inv, inv_one]
    rw [this]; exact U.inv_mem ha

include he hes in
theorem sub1_open (U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) (hU : IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r))) :
    IsOpen (sub1 g v h e U : Set ((g.Qs v h).x.G r)) := by
  have hfc : Continuous (fun p : (g.Qs v h).x.G r => (splitPlacePoint g v h e p 1)⁻¹) :=
    ((continuous_splitEmbed g v h e he hes).comp (continuous_id.prodMk continuous_const)).inv
  have h2 : Continuous (fun p : (g.Qs v h).x.G r => ((splitPlacePoint g v h e p 1)⁻¹)⁻¹) := continuous_inv.comp hfc
  have hf : Continuous (fun q : (g.Qs v h).x.G r => splitPlacePoint g v h e q 1) := by simpa only [inv_inv] using h2
  exact hU.preimage hf

include he hes in
theorem sub2_open (U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) (hU : IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r))) :
    IsOpen (sub2 g v h e U : Set ((g.Qs v h).x.G r)) := by
  have hfc : Continuous (fun p : (g.Qs v h).x.G r => (splitPlacePoint g v h e 1 p)⁻¹) :=
    ((continuous_splitEmbed g v h e he hes).comp (continuous_const.prodMk continuous_id)).inv
  have h2 : Continuous (fun p : (g.Qs v h).x.G r => ((splitPlacePoint g v h e 1 p)⁻¹)⁻¹) := continuous_inv.comp hfc
  have hf : Continuous (fun q : (g.Qs v h).x.G r => splitPlacePoint g v h e 1 q) := by simpa only [inv_inv] using h2
  exact hU.preimage hf

theorem ker_inv (U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) (L : (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) →ₗ[ℂ] ℂ)
    (c₁ c₂ p₁ p₂ : (g.Qs v h).x.G r) (h₁ : p₁ ∈ sub1 g v h e U) (h₂ : p₂ ∈ sub2 g v h e U) :
    L (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e (c₁ * p₁) (c₂ * p₂))) = L (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e c₁ c₂)) := by
  have e1 : splitPlacePoint g v h e (c₁ * p₁) (c₂ * p₂) = splitPlacePoint g v h e c₁ c₂ * (splitPlacePoint g v h e p₁ 1 * splitPlacePoint g v h e 1 p₂) := by
    rw [← splitEmbed_mul, ← splitEmbed_mul, mul_one, one_mul]
  rw [e1, leftCosetIndicator_mul U _ _ (U.mul_mem h₁ h₂)]
end glob
end ArtinGaloisProofs.SplitPairEmbedding
