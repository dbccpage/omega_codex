import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.Conclusion
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.UnramifiedWeilDeligne
set_option autoImplicit false

theorem ArtinGalois.Fam.DescentLocalUnramified.parametersAbovePDescentReduction_holds : ArtinGalois.Fam.DescentLocalUnramified.ParametersAbovePDescentReduction := by
  unfold ArtinGalois.Fam.DescentLocalUnramified.ParametersAbovePDescentReduction
  intro q1 q2 q3 q4 hH hD hC hW
  exact ArtinGaloisProofs.DescentLocalUnramified.join hW hH hD hC q1 q2 q3 q4

theorem ArtinGalois.Fam.DescentLocalUnramified.weilDeligneUnramifiedSum_holds : ArtinGalois.Fam.DescentLocalUnramified.WeilDeligneUnramifiedSum := ArtinGaloisProofs.DescentLocalUnramified.weilDeligne_unramified_iff_sum
