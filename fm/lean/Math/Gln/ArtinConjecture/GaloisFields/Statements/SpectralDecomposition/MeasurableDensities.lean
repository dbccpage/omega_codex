import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.DensityFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AdelicMeasuresSpectralDensities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open LocalCorrespondence (lf)
def MeasurableDensitySpectralMeasure : Prop := AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ)
  (U : Subgroup (GT T r)) (μ : Measure (GT T r)), T ⊆ Sg → Z.Unr Sg → Measurable h₀ → μ.IsHaarMeasure → IsOpen (U : Set (GT T r)) →
  IsCompact (U : Set (GT T r)) → (∀ w ∈ T, ∀ y g, h₀ (g * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ g) →
  (∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → ∃ L B, 0 < L ∧ 0 ≤ B ∧ Z.InPoincareClosure Sg (Z.P fun g => h₀ g * h (prT T g)) ∧
    Lev L (Z.P fun g => h₀ g * h (prT T g)) ∧ Z.Sob j B (Z.P fun g => h₀ g * h (prT T g)) ∧
    ∀ g, IntegrableOn (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) Z.DU Z.μU ∧
      ∀ u : AdelicUpperUnipotent k r, Summable fun a : RationalGeneralLinear k r => ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) →
  (∀ u : AdelicUpperUnipotent k r, (∀ w ∉ T, cpt w u.1 = 1) → (∀ i j, (u.1.val i j).1 = if i = j then 1 else 0) → ∀ g, h₀ (u.1 * g) = h₀ g) →
  ∃ (ν₀ : Measure (Dat k)) (W : Dat k → GT T r → ℂ), IsFiniteMeasure ν₀ ∧ (∀ y, Measurable fun x => W x y) ∧
    (∀ x y, ∀ u ∈ U, W x (y * u) = W x y) ∧
    (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x ∧ ∀ (w : T) (σ : LocalCorrespondence.Irr (lf w.1) r) (y : GT T r), IsobaricHasFiniteParameter rec w.1 S (rec _ r σ) → σ.Generic →
      (fun a => W x (Function.update y w a)) ∈ σ.Wh (Z.ψl w.1)⁻¹) ∧
    ∀ h : GT T r → ℂ, HasCompactSupport h → (∀ y, ∀ u ∈ U, h (y * u) = h y) → ∀ ν d,
      Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d → Integrable (fun x => ∫ y, h y * W x y ∂μ) ν₀ ∧
      ∀ F, IsBoundedMeasurable₃ F → ∫ x, F x * d x ∂ν = ∫ x, F x * ∫ y, h y * W x y ∂μ ∂ν₀
def MeasurableDensityOfSpectralMeasure : Prop := Tree → SMa' → SMb' → TrMeas → MeasurableDensitySpectralMeasure
end ArtinGalois.AdelicMeasuresSpectralDensities
namespace ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs
def DensityChangeOfMeasurableSlices : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → LocalWhittakerBounds → SliceN' → SMa' → MeasurableDensitySpectralMeasure → TrMeas → TrEx → DensityChangeOfMeasureHolds
def YTrivS : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → MeasurableDensitySpectralMeasure → TrMeas → TrivS7
def UniquenessOfMeasurableDensity : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → MeasurableDensitySpectralMeasure → TrMeas → TruncatedMeasureUniqueClaim
def J2 : Prop := TrEx → DensityChangeOfMeasureHolds → LocalMeanProductLimitClaim → TruncatedMeasuresExistClaim → TruncatedMeasuresConvergeClaim → TrivS7 → TruncatedMeasureUniqueClaim → L7N
end ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData
