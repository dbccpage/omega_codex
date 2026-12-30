import Gln.Functoriality.Statements.ArchimedeanParameters.CharacterDefs
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Parameters
open Quaternion
noncomputable section
namespace ArchimedeanWeilGroup
def W6a : Prop := ∀ (Γ : Subgroup (Quaternion ℝ)ˣ) (ρ : Representation ℂ Γ (Fin 2 → ℂ)) (k : ℕ),
  ∃ R : Representation ℂ Γ (Fin (k + 1) → ℂ), ArchimedeanLanglandsParameter.IsSym k ρ R
structure ArchimedeanWeilGroupFacts : Prop where
  l1 : L1
  w2 : W2
  w3 : W3
  w3e : W3e
  w4a : W4a
  w4s : W4s
  w4b : W4b
  w4c : W4c
  w4d : W4d
  w5 : W5
  w6a : W6a
end ArchimedeanWeilGroup
end
