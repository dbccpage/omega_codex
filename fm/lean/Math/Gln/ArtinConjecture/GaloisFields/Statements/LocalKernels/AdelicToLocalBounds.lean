import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TestDataLocalBounds
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

def BddLoc : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ) (v : (places k).V)
  (D : FiniteLocalData g n), D.IsAdmissibleLocalData₂ → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D →
    (∀ h, ∃ B : ℝ, ∀ x, ‖D.Φs v h x‖ ≤ B) ∧ (∀ h, ∃ B : ℝ, ∀ x, ‖D.Φi v h x‖ ≤ B)
end ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
