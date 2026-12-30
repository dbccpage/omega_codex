import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.TwistedPointReduction
set_option autoImplicit false

theorem ArtinGalois.Fam.TwistedPointSystem.n_join_holds : ArtinGalois.Fam.TwistedPointSystem.N_join := by
  unfold ArtinGalois.Fam.TwistedPointSystem.N_join
  exact ArtinGaloisProofs.TwistedPointSystem.join
