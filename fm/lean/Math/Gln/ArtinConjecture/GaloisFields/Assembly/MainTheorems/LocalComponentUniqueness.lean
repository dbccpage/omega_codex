import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
set_option autoImplicit false

theorem ArtinGalois.TopN2.localComponentsUniqueOf_holds : ArtinGalois.TopN2.LocalComponentsUniqueOf := by
  unfold ArtinGalois.TopN2.LocalComponentsUniqueOf ArtinGalois.TopN.LocUnique
  intro _ F _ _ n φ v σ σ' h h'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ArtinGaloisProofs.LocalComponentUniqueness.iso_zero σ σ'
  · exact ArtinGaloisProofs.LocalComponentUniqueness.localComponent_unique hn h h'
