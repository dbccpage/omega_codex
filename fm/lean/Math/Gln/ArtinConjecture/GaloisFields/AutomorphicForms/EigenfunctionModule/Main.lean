import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.Construction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.RationalInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
set_option autoImplicit false
open ArtinGaloisProofs.EigenfunctionModule₂

theorem ArtinGalois.AutomorphicHeckeAnalysis.Mo.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mo.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mo.J
  intro h2 h9 h5 h11 _
  exact eigenfunction_module_of_stability_facts moGoodLin h2 moGoodDer moDerLin h5 moEigR moEigDer moDerTr h9 moRat h11
