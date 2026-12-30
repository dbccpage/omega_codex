import Gln.ArtinConjecture.GaloisFields.Families.DatumGalois.CharacterWeights

set_option autoImplicit false

theorem ArtinGalois.Fam.F0_join.pPsi_holds : ArtinGalois.Fam.F0_join.CharacterAndWeightProperties := by
  unfold ArtinGalois.Fam.F0_join.CharacterAndWeightProperties
  intro hyp B d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hB D hD
  obtain ⟨h1, h2, h3, h4⟩ := ArtinGaloisProofs.F0K_psi.first_part (d6 := d6) (d8 := d8) hD
  obtain ⟨t, hcos⟩ := ArtinGaloisProofs.F0K_psi.cosets (d6 := d6) hyp hD
  exact ⟨h1, h2, h3, h4, fun P hP j hj => ArtinGaloisProofs.F0K_psi.crys_part hD hP hj,
    fun P _ j hj hE γ => ArtinGaloisProofs.F0K_psi.ht_part hB hD hj hE γ, t, hcos,
    fun τ hτ => ArtinGaloisProofs.F0K_psi.dist_part hB hD hcos τ hτ⟩
