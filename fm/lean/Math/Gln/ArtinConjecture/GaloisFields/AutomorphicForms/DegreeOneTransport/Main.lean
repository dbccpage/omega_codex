import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DegreeOneTransport.CuspForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.Main
set_option autoImplicit false

theorem ArtinGalois.ComparisonReductions.nOne_holds : ArtinGalois.ComparisonReductions.NOne := by
  unfold ArtinGalois.ComparisonReductions.NOne ArtinGalois.LocalConstantInductionReductions.NOne
  exact fun L2 hLoc L hB => ArtinGaloisProofs.e_one.one L2 L hB (ArtinGalois.ComparisonReductions.nComp_holds L2 hLoc L hB.1)
