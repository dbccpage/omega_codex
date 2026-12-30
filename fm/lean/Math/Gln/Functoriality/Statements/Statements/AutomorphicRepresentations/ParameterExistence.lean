import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
open NumberField
namespace AutomorphicRepresentation
def AllRecFin : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : Rep F n),
  ∃ φ, π.RecFin rec φ
def AllRec : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : Rep F n),
  ∃ φ, π.Rec rec φ
end AutomorphicRepresentation
