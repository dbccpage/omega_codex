import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.PermutationResolutionRestriction

open CategoryTheory Limits

theorem vanishes_of_equiv {G K A : Type} [Group G] [Group K] [AddCommGroup A]
    (e : G ≃* K) (σ : Representation ℤ K A) (b : ℕ) (h : ArtinAllFieldsProofs.Dim.Vanishes σ b) :
    ArtinAllFieldsProofs.Dim.Vanishes (σ.comp e.toMonoidHom) b := fun i hi =>
  IsZero.of_iso (h i hi)
    (groupHomology.mapIso (A := Rep.of (σ.comp e.toMonoidHom)) (B := Rep.of σ) e
      (LinearEquiv.refl ℤ A) (fun _ => rfl) i)

end ArtinAllFieldsLemmas.PermutationResolutionRestriction

namespace ArtinAllFieldsProofs.Dim

theorem actRestrict_holds : ArtinAllFieldsProofs.Dim.ActRestrict := by
  unfold ArtinAllFieldsProofs.Dim.ActRestrict
  intro Γ A _ _ ρ H h F hF
  have : Finite F := hF
  let e : F ≃* F.map H.subtype := F.equivMapOfInjective H.subtype H.subtype_injective
  have : Finite (F.map H.subtype) := Finite.of_equiv F e.toEquiv
  exact ArtinAllFieldsLemmas.PermutationResolutionRestriction.vanishes_of_equiv e
    (ρ.comp (F.map H.subtype).subtype) 0 (h _ inferInstance)

end ArtinAllFieldsProofs.Dim
