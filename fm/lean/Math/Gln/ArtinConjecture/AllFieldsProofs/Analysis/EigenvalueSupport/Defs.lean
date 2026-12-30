import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open CategoryTheory

structure FinFree {R : Type} [CommRing R] (Q : ArtinAllFields.OperatorCalculus.Cx R) : Prop where
  proj : ∀ i, Module.Projective R (Q.X i)
  fin : ∀ i, Module.Finite R (Q.X i)
  bdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (Q.X i)

end ArtinAllFieldsProofs.InducedTowerSupport
