import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.UnramifiedTwist
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section

theorem ArtinGalois.EL.rankOneReduction_holds : ArtinGalois.EL.RankOneReduction₂ := by
  intro hM hNP hk _hTw F K _ _ _ _ _
  exact ⟨fun χ v hn => ⟨ArtinGaloisProofs.e_r1.unr_iff hM hNP hk χ hn v, ArtinGaloisProofs.e_r1.loc_mul χ hn v, ArtinGaloisProofs.e_r1.loc_norm χ hn v,
      ArtinGaloisProofs.e_r1.loc_cont' χ hn v⟩,
    fun χ χ' ξ h1 h2 h3 h v y => ArtinGaloisProofs.e_r1.loc_prod hM hNP hk χ χ' ξ h1 h2 h3 h v y,
    fun χ χ' hn hn' hae v w e he y z hz => ArtinGaloisProofs.e_r1.loc_norm_res hM hNP hk χ χ' hn hn' hae v w e he y z hz,
    fun f g χ v hf hg hn hae hu => ArtinGaloisProofs.e_r1.unr_tw hM hNP hk f g χ v hf hg hn hae hu⟩
