import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.CocycleHypotheses
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaCocycle.KernelFormIntegral
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.RayIntegralClosed
import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.Assembly
import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.CycleProperty
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.Main
namespace ArtinGalois.ZA
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.OmegaClosedThetaDecay
theorem firstCyclePairing_holds : DualCycleIntegralHypothesis := by
  have h := dualCycleIntegralOfFormLemmas_holds tool kernelFormIntegral_holds.1
    (ArtinGalois.RayForm.beT_of_rayFormClosed_of_omegaIntegralEq ArtinGalois.RayForm.rayFormClosedOfTheta_holds ArtinGalois.RayForm.omegaIntegralEqRayFormWedgeOfTheta_holds thD holoC_holds divD omegaIntegrandAlternating_holds (omegaIntegrableOfThetaDecay_holds thD))
  first
  | exact h theta_decay_at_infinity_holds thetaDecayAtZero_holds t2_holds pullS quo_holds quoL_holds stY s1
  | exact h theta_decay_at_infinity_holds thetaDecayAtZero_holds t2_holds pullS quo_holds stY s1
  | exact h theta_decay_at_infinity_holds thetaDecayAtZero_holds t2_holds pullS quo_holds quoL_holds stY
end ArtinGalois.ZA
