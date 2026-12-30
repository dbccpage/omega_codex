import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.MainKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Eigenvalues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.CuspLemma
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedSubtower.Frobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusPower.ProLAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main

namespace PadicSections
namespace G

theorem datumNormProperty_final : DatumNormProperty := datum_normProperty_of_towerGroup (norm_of_universalTransfer universalTransferCharacterTrivial_holds)

theorem twDatumC_final : TwDatumC := twDatumC_close twLayer datumNormProperty_final datum_rankProperty

theorem towerKummerTheory_holds : TowerKummerTheory := towerKummerTheory_of_layerTowerEqTower twLayer

theorem twSep_final : InertiaGroupsSeparated := inertiaGroupsSeparated_of_character_datum twDatumC_final

theorem twBlockOneC_final : TwBlockOneC :=
  twBlockOneC_close twLayer datumNormProperty_final datum_rankProperty twEigC_close

theorem twSub_final : matchRestrictsToLayer :=
  twSub_close twLayer restriction_to_unramified_tower (frobenius_restricts_to_unramified_tower restriction_to_unramified_tower galois_towerGroup_isProL)

theorem twCusp_final : MatchPreservesCuspInertia := twCusp_close twSep_final

theorem twStep_final (hPt : matchFixedPlaceTransfer) (hPu : frobeniusPush) (hOut : ∀ l, cuspPreservingIsoLift l) :
    matchExtendsByPlace :=
  twStep_close twLayer datumNormProperty_final datum_rankProperty (frobenius_pow_acts_pro_l towerKummerTheory_holds) twEigC_close hPt hPu hOut

end G
end PadicSections
