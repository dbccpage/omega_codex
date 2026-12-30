import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BlockIdempotents.BernsteinLifting
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.h0_bern_N2_holds : ArtinGalois.Fam.H0_bern_N2 := by
  unfold ArtinGalois.Fam.H0_bern_N2
  exact ArtinGaloisProofs.BernsteinBlockIdempotentAction.H0_bern_of
