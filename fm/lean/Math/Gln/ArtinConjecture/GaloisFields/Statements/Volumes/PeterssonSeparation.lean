import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeterssonSatakeSeparation

def PeterssonOrthogonalOfUnitarySatakeNe : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (N : ℕ)
  (ψ φ : RamanujanSelberg.G k N → ℂ) (u : RamanujanSelberg.Pl k) (a a' : Multiset ℂ), RamanujanSelberg.IsCuspForm ψ → RamanujanSelberg.IsCuspForm φ →
  (∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, (∀ x, ψ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * ψ x) ∧ ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x) →
  RamanujanSelberg.Sat u ψ a' → RamanujanSelberg.Sat u φ a → (∀ z ∈ a, ‖z‖ = 1) → (∀ z ∈ a', ‖z‖ = 1) → a ≠ a' → ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.peterssonProduct g ψ φ = 0

end ArtinGalois.AutomorphicHeckeAnalysis.PeterssonSatakeSeparation
