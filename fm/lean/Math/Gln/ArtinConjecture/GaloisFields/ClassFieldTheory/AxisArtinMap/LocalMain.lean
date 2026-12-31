import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.Splitting
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.WellDefined
set_option autoImplicit false

theorem ArtinGalois.Fam.LocalArtinImage.n_LocWd_holds : ArtinGalois.Fam.LocalArtinImage.N_LocWd := by
  unfold ArtinGalois.Fam.LocalArtinImage.N_LocWd
  intro hGT hES hPN hAK
  exact ArtinGaloisProofs.LocalArtinImage.locWd hGT hES hPN hAK (ArtinGaloisProofs.LocalArtinImage.splitE hGT)

theorem ArtinGalois.Fam.LocalArtinImage.n_LocTot_holds : ArtinGalois.Fam.LocalArtinImage.N_LocTot := by
  unfold ArtinGalois.Fam.LocalArtinImage.N_LocTot
  intro hGT _ _ _
  exact ArtinGaloisProofs.LocalArtinImage.locTot hGT
