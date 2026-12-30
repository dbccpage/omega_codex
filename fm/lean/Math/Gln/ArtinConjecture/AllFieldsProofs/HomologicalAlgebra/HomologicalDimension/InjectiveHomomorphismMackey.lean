import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.InjectiveHomomorphismMackey

open CategoryTheory Limits

open ArtinAllFieldsProofs.Dim

theorem vanishes_of_equiv {G H A : Type} [Group G] [Group H] [AddCommGroup A]
    (e : G ≃* H) (ρG : Representation ℤ G A) (ρH : Representation ℤ H A)
    (he : ∀ g, ρH (e g) = ρG g) {b : ℕ} (h : Vanishes ρG b) : Vanishes ρH b := by
  intro i hi
  refine (h i hi).of_iso ?_
  exact (groupHomology.mapIso (A := Rep.of ρG) (B := Rep.of ρH) e (LinearEquiv.refl ℤ A)
    (fun g => by ext x; simp [he]) i).symm

theorem of_injective (hM : MackeyInd) : OfInjective := by
  intro Γ Δ _ _ b hb ι hι A _ ρ hρ
  classical
  let e : Δ ≃* ι.range := MonoidHom.ofInjective hι
  let ρ' : Representation ℤ ι.range A := ρ.comp e.symm.toMonoidHom
  have h1 : ∀ F : Subgroup ι.range, Finite F → Vanishes (ρ'.comp F.subtype) 0 := by
    intro F hF
    let e1 : (F.comap e.toMonoidHom) ≃* F :=
      { toFun := fun x => ⟨e x.1, x.2⟩
        invFun := fun y => ⟨e.symm y.1, by simp⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (map_mul e _ _) }
    have : Finite (F.comap e.toMonoidHom) := Finite.of_equiv _ e1.toEquiv.symm
    refine vanishes_of_equiv e1 _ _ ?_ (hρ _ this)
    intro g
    show ρ (e.symm (e g.1)) = ρ g.1
    rw [e.symm_apply_apply]
  have h2 := hb _ _ (hM Γ ι.range A ρ' h1)
  have h3 : Vanishes ρ' b := fun i hi =>
    (h2 i hi).of_iso (groupHomology.indIso ι.range (Rep.of ρ') i).symm
  refine vanishes_of_equiv e.symm ρ' ρ ?_ h3
  intro g
  rfl

end ArtinAllFieldsLemmas.InjectiveHomomorphismMackey

theorem ArtinAllFieldsProofs.Dim.ofInjOfMackey_holds : ArtinAllFieldsProofs.Dim.OfInjOfMackey := by
  unfold ArtinAllFieldsProofs.Dim.OfInjOfMackey
  exact ArtinAllFieldsLemmas.InjectiveHomomorphismMackey.of_injective
