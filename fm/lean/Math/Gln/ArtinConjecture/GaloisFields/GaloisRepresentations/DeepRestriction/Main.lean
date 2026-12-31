import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeepRestriction.SummandConductor
set_option autoImplicit false

theorem ArtinGalois.DeepRestrictionCharacters.deepResC2_holds : ArtinGalois.DeepRestrictionCharacters.DeepResC2 := by
  unfold ArtinGalois.DeepRestrictionCharacters.DeepResC2
  intro hR hC
  unfold ArtinGalois.DeepLocalFacts.DeepRes
  intro a ε r hL x z j n hn hodd M
  obtain ⟨e₁, he⟩ := hR a ε r hL x z j n hn hodd M
  refine ⟨e₁, ?_⟩
  intro e he1 σ hσ U hU hS ι _ d Us s hsum i hi
  obtain ⟨χ, X, hX⟩ := hS
  obtain ⟨J, hJinj, hJV⟩ := ArtinGaloisProofs.deepRes.inj_of_isSum hsum
  exact ArtinGaloisProofs.deepRes.key hL hC M U χ X hX (he e he1 σ hσ U hU χ X hX) (Us i) hi (J i) (hJinj i) (s i) (hJV i)
