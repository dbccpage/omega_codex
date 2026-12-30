import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SobolevRegularity
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.BoundedLocalFactor
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SpectralKernelConditional
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SpectralKernel
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.IsometricFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalFormalSeries
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocallyConstantSlicePairing
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.AdelicToLocalBounds
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TestDataBounded
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.MirabolicSubgroup
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalDataOfSums
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TotalVariation
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralSteps
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.SatakeNormalisation
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L13
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical

def Sized {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {n : ℕ} (D : FiniteLocalData g n) : Prop :=
  ∃ (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ), 1 ≤ B ∧ Size g D.Φ B Lv y
section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
  (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ)
def SizedLocalComparisonAtPlace (Mv : LocalMeanFamily T g n r) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), Sized D → Sized D' → v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' → HasLocalMean T g n r M v D → HasLocalMean T g n r M v D' →
    (∀ c, Continuous (Mv v D c) ∧ Continuous (Mv v D' c)) → ∀ Λ Λ' : ConfigurationMeasure k,
    IsLamP g _ r (S.Φa * D.Φ) M P Λ → IsLamP g _ r (S.Φa * D'.Φ) M P Λ' →
    ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * Mv v D' c t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Mv v D c t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
end body
def SizedEpsilonComparison : Prop := ForLargeUniformSystems fun _ _ _ _ _ _ _ _ _ T gc g _ n O κ Tw S M r => SizedLocalComparisonAtPlace T gc g n O κ Tw S M r (MvC T g n r M)

section reg
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sv
set_option synthInstance.maxHeartbeats 400000
def SliceRegularitySizedData : Prop := ForLargeUniformSystems fun k _ _ _ _ _ _ _ _ _ _ g _ n _ _ _ S M r => ∀ D : FiniteLocalData g n, Sized D →
  ∀ (t : ValuationSlice k) (T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) (H : GT T r → ℂ),
    ArtinGalois.SliceCentralCharacter.slice g (2 * n + 1) r (S.Φa * D.Φ) M t = (fun a => h₀ a * H (prT T a)) →
    (∀ w ∈ T, ∀ y a, h₀ (a * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ a) → (∃ y, H y ≠ 0) → ∃ Sg, BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder (g.Z r) M Sg T h₀
end reg

section kspec
open ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
def KSpecS5 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v)
  (r' : ℕ) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∃ j₀ : ℕ,
  ∀ (S₀ : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ),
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

def KSpecI5 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v)
  (r' : ℕ) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∃ j₀ : ℕ,
  ∀ (S₀ : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ),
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
end kspec

open ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor
def SizedKernelComparisonOfFactorisation : Prop := ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation.KernelFactorizationIsometric → ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocS2 → ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocI2 → ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkS2 →
  ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkI2 → SliceRegularitySizedData → ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc → ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3 → ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists → ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx →
  KSpecS5 → KSpecI5 → ArtinGalois.AutomorphicHeckeAnalysis.ConditionalGenericData.DataX2 → ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents → ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.LiftM → ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.TotalVariationIndepOfPlaces →
  ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensities → SMb' → WeilDeligneDictionary.Checks →
  ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport.LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso →
  Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → SliceN' → SMa' → MeasurableDensitySpectralMeasure → TrMeas → TrEx →
  ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc → SizedEpsilonComparison
end ArtinGalois.AutomorphicHeckeAnalysis.L13
