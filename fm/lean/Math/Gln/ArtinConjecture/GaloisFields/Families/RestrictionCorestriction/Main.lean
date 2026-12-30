import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealHigherLevel
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.resCorOfGaloisPermutation_holds : ArtinGalois.Fam.ResCorOfGaloisPermutation := by
  unfold ArtinGalois.Fam.ResCorOfGaloisPermutation
  intro hOps hGS hPE
  unfold ArtinGalois.Fam.ResCor
  intro B D c W0 n 𝔞 hp hk
  have h0 := ArtinGaloisProofs.ResCorCochainOperators.openId0 hp hk
  obtain ⟨c0, hc0⟩ := hOps.2.2.1 B D c W0 0 𝔞 h0
  obtain ⟨cn, hcn⟩ := hOps.2.2.1 B D c W0 n (ArtinGalois.Fam.bI D c n 𝔞) (ArtinGaloisProofs.ResCorCochainOperators.open_baseChange_ideal h0)
  refine ⟨max (max c0 cn) 1, fun cc hcc => ?_⟩
  have H0 := hc0 cc (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc)
  have Hn := hcn cc (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc)
  have h1 : 1 ≤ cc := le_trans (le_max_right _ _) hcc
  obtain ⟨Y, hY, hY2⟩ := ArtinGaloisProofs.ResCorCochainOperators.exists_Y (D := D) (n := n) h1
  exact ⟨ArtinGaloisProofs.ResCorCochainOperators.chU (ArtinGaloisProofs.ResCorCochainOperators.restrictionSemilinear H0 Hn), ArtinGaloisProofs.ResCorCochainOperators.chD (ArtinGaloisProofs.ResCorCochainOperators.corestrictionSemilinear H0 Hn Y hY),
    ⟨_, ArtinGaloisProofs.ResCorCochainOperators.isResCorOperator_resCorRepHom H0 Hn Y hY, ⟨Homotopy.ofEq (ArtinGaloisProofs.ResCorCochainOperators.cor_res H0 Hn Y hY)⟩⟩,
    fun w i ψn ψ0 hw hi hiN hn h0 => ArtinGaloisProofs.ResCorCochainOperators.cl_T H0 Hn Y hY h1 hY2 w i ψn ψ0 hw hi hiN hn h0,
    fun w ψn ψ0 hw hn h0 => ArtinGaloisProofs.ResCorCochainOperators.resCorHomotopyCommute_inverse_hecke H0 Hn Y hY h1 hY2 w ψn ψ0 hw hn h0,
    fun hh ψn ψ0 hn h0 => ArtinGaloisProofs.ResCorCochainOperators.cl_H H0 Hn Y hY h1 hY2 hh ψn ψ0 hn h0,
    fun w π ψn ψ0 hw hn h0 => ArtinGaloisProofs.ResCorCochainOperators.cl_U H0 Hn Y hY h1 hY2 w π ψn ψ0 hw hn h0,
    fun γ hγ hγ' φn φ0 hn h0 => ArtinGaloisProofs.ResCorCochainOperators.cl_G H0 Hn Y hY h1 hGS hPE γ hγ hγ' φn φ0 hn h0⟩
