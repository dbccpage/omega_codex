import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceMeasureTransport
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation
open DworkFamily.St ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.L8

def TotalVariationIndepOfPlaces : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → SMa' →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 0 < r → ∃ j : ℕ,
  ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
    (d d' : ArtinGalois.Pair.Dat k → ℂ),
    Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B → Z.Sob j B w →
    Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∫⁻ x, ‖d x‖ₑ ∂ν = ∫⁻ x, ‖d' x‖ₑ ∂ν'
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation
