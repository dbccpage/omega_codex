import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SizedKernels
set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L13
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sv
open ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
open ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor
def KSpecS6 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (r' : ℕ) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∃ j₀ : ℕ,
  ∀ (v : (places k).V) (h : (places k).split v) (S₀ : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ),
    (∀ j ≤ j₀, ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) j S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀) →
  ∀ (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (K : ArtinGalois.Pair.Dat k → (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ),
    IsFiniteMeasure ν₀ → (∀ f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant f → HasCompactSupport f →
      Measurable fun x => K x f) → (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum S₀ (r' + 1) S x) →
    ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity (g.Z (r' + 1)) S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ν₀ K →
  ∀ e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K, Continuous e → Continuous e.symm → (∀ y, ‖e y‖ = ‖y‖) →
    (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) →
  ∀ μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)), μ.IsHaarMeasure → μ.IsMulRightInvariant →
  ∀ (ι : Type) [Countable ι] (hF : ι → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ),
    (∀ i, IsLocallyConstant (hF i) ∧ HasCompactSupport (hF i)) →
  ∀ (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K)) (P0 : Subgroup ((g.Qs v h).x.G (r' + 1)))
    (ψ0 : (g.Qs v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qs v h).x.G (r' + 1))),
    IsCompactMirabolicDatum (g.Qs v h).D.ψ V₀ P0 ψ0 → IsCompactMirabolicDatum (g.Qs v h).D.ψ⁻¹ V₀ P0 (fun g => (ψ0 g)⁻¹) → IsHaarProbabilityOnSubgroup P0 μ0 →
    (∀ i y (κ₁ κ₂ : (g.Qs v h).x.G (r' + 1)), κ₁ ∈ P0 → κ₂ ∈ P0 → κ₁.val ∈ V₀ → κ₂.val ∈ V₀ →
      hF i (y * splitPlacePoint g v h e κ₁ κ₂) = hF i y) →
  ∀ᵐ x ∂ν₀, ∀ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1)) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (r' + 1)),
    IsobaricHasFiniteParameter rr (g.Qs v h).w St (rr (g.Qs v h).x (r' + 1) σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) St (rr _ (r' + 1) σb) →
    IsConjugateTransport₂ σb σ₂ → σ₁.Generic → σb.Generic → σ₂.Generic →
    ∃ (C : ℂ) (W₁ W₂ : (g.Qs v h).x.G (r' + 1) → ℂ), W₁ ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹ ∧ W₂ ∈ σ₂.Wh (g.Qs v h).D.ψ ∧
      SpecialD (g.Qs v h).D V₀ W₁ ∧ SpecialD (g.Qs v h).D V₀ W₂ ∧ IsLocallyConstant W₁ ∧ IsLocallyConstant W₂ ∧
      ∀ i, K x (hF i) = C * ∫ y, hF i y * (W₁ (y ⟨_, split_place_mem_placesAbove g v h⟩) *
        W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, conjOf_split_place_mem_placesAbove g v h⟩))) ∂μ

def KSpecI6 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (r' : ℕ) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∃ j₀ : ℕ,
  ∀ (v : (places k).V) (h : ¬ (places k).split v) (S₀ : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ),
    (∀ j ≤ j₀, ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) j S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀) →
  ∀ (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (K : ArtinGalois.Pair.Dat k → (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ),
    IsFiniteMeasure ν₀ → (∀ f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant f → HasCompactSupport f →
      Measurable fun x => K x f) → (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum S₀ (r' + 1) S x) →
    ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity (g.Z (r' + 1)) S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ν₀ K →
  ∀ μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)), μ.IsHaarMeasure → μ.IsMulRightInvariant →
  ∀ (ι : Type) [Countable ι] (hF : ι → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ),
    (∀ i, IsLocallyConstant (hF i) ∧ HasCompactSupport (hF i)) →
  ∀ (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (P0 : Subgroup ((g.Qi v h).x.G (r' + 1)))
    (ψ0 : (g.Qi v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qi v h).x.G (r' + 1))),
    IsCompactMirabolicDatum (g.Qi v h).Dx.ψ V₀ P0 ψ0 → IsHaarProbabilityOnSubgroup P0 μ0 →
    (∀ i y (κ : (g.Qi v h).x.G (r' + 1)), κ ∈ P0 → κ.val ∈ V₀ → hF i (y * inertPlacePoint g v h κ) = hF i y) →
  ∀ᵐ x ∂ν₀, ∀ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x →
    ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1), IsobaricHasFiniteParameter rr (g.Qi v h).w St (rr (g.Qi v h).x (r' + 1) σ') → σ'.Generic →
    ∃ (C : ℂ) (W' : (g.Qi v h).x.G (r' + 1) → ℂ), W' ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ ∧ SpecialD (g.Qi v h).Dx V₀ W' ∧
      IsLocallyConstant W' ∧
      ∀ i, K x (hF i) = C * ∫ y, hF i y * W' (y ⟨_, inert_place_mem_placesAbove g v h⟩) ∂μ
def SizedKernelComparisonUniformIndex : Prop := ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation.KernelFactorizationIsometric → ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocS2 → ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocI2 → ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkS2 →
  ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkI2 → SliceRegularitySizedData → ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc → ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3 → ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists → ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx →
  KSpecS6 → KSpecI6 → ArtinGalois.AutomorphicHeckeAnalysis.ConditionalGenericData.DataX2 → ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents → ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.LiftM → ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.TotalVariationIndepOfPlaces →
  ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensities → SMb' → WeilDeligneDictionary.Checks →
  ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso →
  Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → SliceN' → SMa' → MeasurableDensitySpectralMeasure → TrMeas → TrEx →
  ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc → SizedEpsilonComparison
end ArtinGalois.AutomorphicHeckeAnalysis.L13
