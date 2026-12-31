import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.LocalConstancy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.RepresentativeCount
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Th.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.Th.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Th.J
  exact fun hA hC => ArtinGaloisProofs.ThetaRegularity.join hA hC ArtinGaloisProofs.ThetaRegularity.repCnt ArtinGaloisProofs.ThetaRegularity.locCst
