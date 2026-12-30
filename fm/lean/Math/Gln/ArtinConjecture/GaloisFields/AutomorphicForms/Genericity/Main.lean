import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.Shalika
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.GenericLocalComponent
open ArtinGalois.F3G
theorem genOf_aux (G : ShalikaGlobalWhittakerNonzero) (P : ExistsGlobalAddCharAtPlace) (S : SelfDual) (T : GenTwist) (L : GenLoc) : ArtinGalois.CuspidalCohomologyInputs.GenIn := by
  unfold ArtinGalois.CuspidalCohomologyInputs.GenIn
  intro K _ _ n φ w σ hφ hl ψ hc h1
  obtain ⟨Ψ, hΨ, hc0, h0⟩ := P K w
  have hne : Ψ ≠ 1 := by
    rintro rfl; exact h0 (by ext x; rfl)
  obtain ⟨Λ, hΛ⟩ := G K n Ψ hΨ hne
  obtain ⟨a, ha, rfl⟩ := S (LocalCorrespondence.lf w) (addCharLocalComponent Ψ w) ψ hc0 h0 hc h1
  exact T (LocalCorrespondence.lf w) n σ (addCharLocalComponent Ψ w) a ha (L K n φ w σ Ψ Λ hΛ hl)
end ArtinGaloisProofs.GenericLocalComponent
theorem ArtinGalois.F3G.genOf_holds : ArtinGalois.F3G.GenOf := by
  unfold ArtinGalois.F3G.GenOf
  exact ArtinGaloisProofs.GenericLocalComponent.genOf_aux
