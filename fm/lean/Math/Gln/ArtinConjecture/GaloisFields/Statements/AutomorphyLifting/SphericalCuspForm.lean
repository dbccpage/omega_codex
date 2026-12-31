import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
set_option autoImplicit false
namespace ArtinGalois.AutomorphyLiftingGlobalData
def SphericalVectorCuspForm : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ), 0 < n →
  RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → SatOf v φ a →
  ∃ χ : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm χ ∧ (∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u χ b) ∧ RamanujanSelberg.Sat v χ a
def SphericalCuspFormOfToCusp : Prop := ToCusp → SphericalVectorCuspForm
def LocalReciprocityOfSpherical : Prop := AutomorphicFormsCorrespondence → SphericalVectorCuspForm → RecLoc
def SatakeCompatibilityOfSphericalCusp : Prop := AutomorphicFormsCorrespondence → SphericalVectorCuspForm → UnramifiedSatakeCompatibility
end ArtinGalois.AutomorphyLiftingGlobalData
