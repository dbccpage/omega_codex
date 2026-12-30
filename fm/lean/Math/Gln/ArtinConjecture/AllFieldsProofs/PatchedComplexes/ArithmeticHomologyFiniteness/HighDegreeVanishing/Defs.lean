import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx

variable {N : ℕ} {K : Type} [Field K] [NumberField K]

def IsNeatOff (S : Set (Pl K)) (U : Subgroup (GA K N)) : Prop :=
  ∀ (a : GA K N) (γ : GL (Fin N) K), part Sᶜ (a⁻¹ * rat γ * a) ∈ U.map (part Sᶜ) → IsOfFinOrder γ → γ = 1

end ArtinAllFieldsProofs.NeatLevelResolution
