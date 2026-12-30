import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PrimeLevel
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.KummerCover
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.FreeAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Fibres
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.NormDivisor
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

namespace PadicSections
namespace K

theorem pairingPerfectPrimeLevel_of_weilReciprocity (hWR : V.WeilReciprocity₂.{0}) : V.WeilPairingPerfectPrimeLevel :=
  ClPerf_gen existsKummerCover_holds ClPerf_free ClPerf_fib kummerCoverNormMemBase_holds kummerRootDivisorEqPullback_holds kummerNormDivisorEqPushforward_holds ClPerf_proj
    normValueEqValueOnPullback_holds kummerRootValueAtConjugatePlace_holds hWR (V.CPMove_gen V.CBaseT_base riemannRoch_algClosed)

end K
end PadicSections
