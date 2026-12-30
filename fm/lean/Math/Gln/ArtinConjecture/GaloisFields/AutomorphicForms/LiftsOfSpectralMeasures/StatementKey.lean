import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceMeasureTransport
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def zeroCoordsAtPlaces {k : Fld} [NumberField k] (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) : Dat k := fun v => if v ∈ Sg then 0 else x v

def LiftLocalisationStrongMultiplicityOne : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → ArtinGalois.PW.TwNorm →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Sg Sg₂ : Finset (RamanujanSelberg.Pl k)) (S : RamanujanSelberg.RealIsobaricSum k) (x : Dat k)
    (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Sg ⊆ Sg₂ → IsDatumOfIsobaricSum Sg r S x →
    lift Sg π F x = lift Sg₂ π F (zeroCoordsAtPlaces Sg₂ x)

def LiftAgreesWithBorel : Prop := Tree → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k)
    (F : (Fin m → ℝ) → ℂ), Measurable F →
    ∃ G : Dat k → ℂ, Measurable G ∧ ∀ S x, IsDatumOfIsobaricSum Sg r S x → G x = lift Sg π F x

end ArtinGalois.AutomorphicHeckeAnalysis
