import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeFamily.CuspidalApproximants
set_option autoImplicit false

theorem ArtinGalois.ZV.baseChangeOpenOfInputs_holds : ArtinGalois.ZV.BaseChangeOpenOfInputs := by
  unfold ArtinGalois.ZV.BaseChangeOpenOfInputs
  intro _ h103 hbc J D c A 𝔊 φ0 𝓕 a b Sl Bz hs hc hom hN hfit X hX R
  exact ArtinGaloisProofs.CuspidalBaseChangeOpenLocus.open_of h103 hbc J D c A 𝔊 φ0 𝓕 a b Sl Bz hs hc hom hN hfit X hX R
