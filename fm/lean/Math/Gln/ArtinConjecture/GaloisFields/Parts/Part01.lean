import Gln.ArtinConjecture.GaloisFields.Parts.Part02
set_option autoImplicit false

theorem ArtinGalois.Fam.CyclicDescentOldform.n_join_holds : ArtinGalois.Fam.CyclicDescentOldform.N_join := by
  unfold ArtinGalois.Fam.CyclicDescentOldform.N_join
  exact ArtinGaloisProofs.CyclicDescentOldform.join
