import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
set_option autoImplicit false
open NumberField DworkFamily.St
namespace ArtinGalois.GL
def EigenvectorAmongTranslates : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (φ ψ : RamanujanSelberg.G k n → ℂ) (v : RamanujanSelberg.Pl k)
  (H : Subgroup (GL (Fin n) (v.adicCompletion k))) (χ : GL (Fin n) (v.adicCompletion k) → ℂ), 0 < n → RamanujanSelberg.IsCuspForm φ →
  ArtinGalois.Aut.Sph φ → IsOpen {x | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ g} → IsOpen (H : Set (GL (Fin n) (v.adicCompletion k))) →
  ψ ∈ ArtinGalois.Aut.SatakeSpan φ → ψ ≠ 0 → (∀ h ∈ H, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v h) = χ h * ψ g) →
  ∃ φ', ArtinGalois.FieldTowers.InSpan φ φ' ∧ φ' ≠ 0 ∧ ∀ h ∈ H, ∀ g, φ' (g * RamanujanSelberg.finitePlaceEmbedding v h) = χ h * φ' g
def EllConj : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (e : ℕ) (w w' : RamanujanSelberg.Pl k), ArtinGalois.Aut.Polarised f →
  IsOpen {x | ∀ g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding w' x) = f.φ g} → UnitaryTraceFormula.IsConjugatePlace w w' → ArtinGalois.FieldTowers.Elliptic e w f → ArtinGalois.FieldTowers.Elliptic e w' f
def E_span : Prop := ArtinGalois.AutomorphyLiftingGlobalData.ToCusp → EigenvectorAmongTranslates
def E_conj : Prop := ArtinGalois.AutomorphyLiftingGlobalData.ToCusp → EigenvectorAmongTranslates → EllConj
def E_transfer : Prop := ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence → ArtinGalois.AutomorphyLiftingGlobalData.StepInf → ArtinGalois.AutomorphyLiftingGlobalData.RecLoc → EigenvectorAmongTranslates → EllConj → UnitaryBaseChange.UnitaryBaseChangeAscent → Transfer
end ArtinGalois.GL
