import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Assembly
import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.SeparationAssembly
import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Part02
set_option autoImplicit false

theorem ArtinGalois.Fam.PointSeparation.n_join2_holds : ArtinGalois.Fam.PointSeparation.PointSeparationOfFibreProperties := by
  unfold ArtinGalois.Fam.PointSeparation.PointSeparationOfFibreProperties
  intro h1 h3 h4
  exact ArtinGaloisProofs.PointSeparation.n_join (ArtinGaloisProofs.PointSeparation.separation_of_parts h1 ArtinGaloisProofs.PointSeparation.qs2 h3 h4)

theorem ArtinGalois.Fam.PointSeparation.n_join_holds : ArtinGalois.Fam.PointSeparation.N_join := ArtinGaloisProofs.PointSeparation.n_join

theorem ArtinGalois.Fam.PointSeparation.qRoots_holds : ArtinGalois.Fam.PointSeparation.QRoots := ArtinGaloisProofs.PointSeparation.roots_holds
