import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ClosedFormHypothesis
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaCocycle.Conclusion
import Gln.ArtinConjecture.GaloisFields.Analysis.HolomorphicSmooth.Main
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.DerivativeDecayMain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormEquivariance.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaKernelShuffle.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormClosed.Main
import Gln.ArtinConjecture.GaloisFields.Analysis.DifferentialForms.WedgeMatrixVector
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaWedgeDecay.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormLeibniz.Main
namespace ArtinGalois.ZA
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.OmegaClosedThetaDecay ArtinGalois.ThetaKernelLeibniz
theorem thD : ThD := thetaDecayOfHolomorphic_holds theta_decay_at_infinity_holds thetaDecayAtZero_holds holoC_holds
theorem divD : QuotientStokesVanishing := divergenceOfQuotient_holds s0_holds quo_holds quoL_holds
theorem kernelFormIntegral_holds : OmC := ⟨omJ_holds divD omegaIntegrandAlternating_holds (omegaIntegrableOfThetaDecay_holds thD) thetaForm_omEq_holds
    (omegaClosedOfLeibniz_holds (omegaDerivOfThetaDecay_holds thD)
      (omegaLeibnizOfKernel_holds thetaKernelSmooth_holds kerCl_holds thClN_holds wedgeCl_holds omegaRayDecay_holds omegaRationalInvariance_holds thD))
    (omegaIdentityOfIntegrable_holds (omegaIntegrableOfThetaDecay_holds thD)), divD, omegaIntegrandAlternating_holds, omegaIntegrableOfThetaDecay_holds thD, thD⟩
end ArtinGalois.ZA
