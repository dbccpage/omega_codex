import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.LocalConditions.UnramifiedDefs

set_option autoImplicit false

open NumberField DworkFamily.St Polynomial
open scoped Matrix
open LocalCorrespondence (lf)
open ArtinAllFieldsProofs.Top.LocallyUnramified

noncomputable section
namespace ArtinAllFieldsProofs.Top.BurnsideMat

def Head : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (S : Set (Matrix (Fin n) (Fin n) K)),
    (∀ V : Submodule K (Fin n → K), (∀ A ∈ S, ∀ x ∈ V, A *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤) → Algebra.adjoin K S = ⊤

end ArtinAllFieldsProofs.Top.BurnsideMat
