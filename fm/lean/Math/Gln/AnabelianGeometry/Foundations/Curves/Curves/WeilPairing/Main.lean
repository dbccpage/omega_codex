import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Basic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.LevelCompatibility

namespace PadicSections
namespace K

open B V

theorem ClPair_main : WeilPairingExists₂.{0} :=
  ClPair_gen CBaseT_base weil_reciprocity_algClosed (CPMove_gen CBaseT_base riemannRoch_algClosed)
    (principalDegreeZeroOfBaseFacts_holds CBaseT_base riemannRoch_algClosed)

theorem ClLev_main : WeilPairingLevelCompat.{0} :=
  weilPairing_level_compatibility_universe_zero CBaseT_base weil_reciprocity_algClosed (CPMove_gen CBaseT_base riemannRoch_algClosed)

end K
end PadicSections
