import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.FromGlobalAndLocal
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.GlobalHeckeCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.LocalArtinMap
set_option autoImplicit false

theorem ArtinGalois.Fam.F8B_hk3.n_Fwd_holds : ArtinGalois.Fam.F8B_hk3.N_Fwd := by
  unfold ArtinGalois.Fam.F8B_hk3.N_Fwd
  intro hT _ hP1
  exact ArtinGaloisProofs.F8k_fwd.fwd ArtinGaloisProofs.F8k_fwd.globHk ArtinGaloisProofs.F8k_fwd.locArt hT hP1
