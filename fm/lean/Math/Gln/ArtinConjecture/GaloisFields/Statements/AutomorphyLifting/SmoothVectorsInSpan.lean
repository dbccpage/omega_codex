import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.EigenvectorsInSpan
set_option autoImplicit false
open NumberField DworkFamily.St
namespace ArtinGalois.GL
def SmoothEigenvectorAmongTranslates : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (φ ψ : RamanujanSelberg.G k n → ℂ) (v : RamanujanSelberg.Pl k)
  (H : Subgroup (GL (Fin n) (v.adicCompletion k))) (χ : GL (Fin n) (v.adicCompletion k) → ℂ), 0 < n → RamanujanSelberg.IsCuspForm φ →
  ArtinGalois.Aut.Sph φ → IsOpen {x | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ g} → IsOpen (H : Set (GL (Fin n) (v.adicCompletion k))) →
  IsCompact (H : Set (GL (Fin n) (v.adicCompletion k))) → ψ ∈ ArtinGalois.Aut.SatakeSpan φ → ψ ≠ 0 →
  IsOpen {x | ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v x) = ψ g} → (∀ h ∈ H, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v h) = χ h * ψ g) →
  ∃ φ', ArtinGalois.FieldTowers.InSpan φ φ' ∧ φ' ≠ 0 ∧ ∀ h ∈ H, ∀ g, φ' (g * RamanujanSelberg.finitePlaceEmbedding v h) = χ h * φ' g
def F_span : Prop := ArtinGalois.AutomorphyLiftingGlobalData.ToCusp → SmoothEigenvectorAmongTranslates
def F_conj : Prop := ArtinGalois.AutomorphyLiftingGlobalData.ToCusp → SmoothEigenvectorAmongTranslates → EllConj
def F_transfer : Prop := ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence → ArtinGalois.AutomorphyLiftingGlobalData.StepInf → ArtinGalois.AutomorphyLiftingGlobalData.RecLoc → SmoothEigenvectorAmongTranslates → EllConj → UnitaryBaseChange.UnitaryBaseChangeAscent → Transfer
end ArtinGalois.GL
