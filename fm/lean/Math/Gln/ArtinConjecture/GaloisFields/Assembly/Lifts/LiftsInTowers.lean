import Gln.ArtinConjecture.GaloisFields.Assembly.Lifts.ThreeStatements
import Gln.ArtinConjecture.GaloisFields.Assembly.Lifts.FirstStatement
import Gln.ArtinConjecture.GaloisFields.Assembly.Lifts.FirstStatementAtP
import Gln.ArtinConjecture.GaloisFields.Assembly.Lifts.DeformationData
import Gln.ArtinConjecture.GaloisFields.Assembly.Lifts.FullStatement
import Gln.ArtinConjecture.GaloisFields.Assembly.Lifts.PolarizedExtension
set_option autoImplicit false
namespace ArtinGalois.AutomorphyLiftingGlobalData
theorem c_pre2_holds : ArtinGalois.AutomorphyLiftingGlobalData.AxisLargeFieldChoiceStep := by
  intro hCl hPi hBel hCM hSR hPF hAF h53 hP1
  exact ArtinGaloisProofs.B3pre2.reduce2 hCl hPF hP1
    (ArtinGaloisProofs.B3pre2.substepA_of_connMove_approx hCl hPi hBel hCM hAF (ArtinGaloisProofs.B3pre2.substepA1_of_slopesRes hCl hPi hSR h53))
    ArtinGaloisProofs.B3pre2.auxiliaryPlacesStatement_holds ArtinGaloisProofs.B3pre2.liftUnramifiedOffP_holds
end ArtinGalois.AutomorphyLiftingGlobalData
