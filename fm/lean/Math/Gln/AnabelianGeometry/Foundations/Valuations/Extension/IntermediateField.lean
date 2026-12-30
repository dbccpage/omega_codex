import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.LimitStatement
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ValuationExtension

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

theorem nrQLUp_holds : ValuationSubringExtendsToClosure := by
  intro K _ L v
  haveI : Algebra.IsAlgebraic L (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) L
  exact valuation_ring_extends_algebraic L (HE.Cl K) inferInstance v

end CrossedMapsToPoints
end G
end PadicSections
