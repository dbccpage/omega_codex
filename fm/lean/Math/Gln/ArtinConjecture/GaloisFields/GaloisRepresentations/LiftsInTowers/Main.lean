import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.FirstStatementAtP
set_option autoImplicit false
namespace ArtinGalois.AutomorphyLiftingGlobalData

theorem z_pre2_holds : ArtinGalois.AutomorphyLiftingGlobalData.LargeFieldChoiceOfConjugation := by
  unfold LargeFieldChoiceOfConjugation
  intro hCl hPi hBel hCM hSR hPF hAF h53 hP1
  exact ArtinGaloisProofs.B3pre2.reduce hCl hPF hP1
    (ArtinGaloisProofs.B3pre2.existsTowerUnramifiedOffP_of_liftsConnectedAboveP hCl hPi hBel hCM hAF (ArtinGaloisProofs.B3pre2.liftsConnectedAboveP_holds hCl hPi hSR h53))
    ArtinGaloisProofs.B3pre2.auxiliaryPlacesStatement_holds ArtinGaloisProofs.B3pre2.liftUnramifiedOffP_holds

end ArtinGalois.AutomorphyLiftingGlobalData
