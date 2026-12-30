import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessStatement
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpecialWhittakerExistence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def SpecEx := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (r' : ℕ) (σ : LocalCorrespondence.Irr x (r'+1)), σ.Generic → ∀ ψ' : AddChar x.K Circle, (ψ' = D.ψ ∨ ψ' = D.ψ⁻¹) → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∃ W ∈ σ.Wh ψ', SpecialD D {p | ∀ i j, ‖(p - 1) i j‖ ≤ (x.q : ℝ) ^ (-(l : ℤ))} W
end ArtinGalois.AutomorphicHeckeAnalysis.SpecialWhittakerExistence
