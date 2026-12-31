import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTwist.TwistSymmetry

namespace PadicSections
namespace G

theorem tower_match_twist : matchTwistStable := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l
  exact matchTwistStableAt_holds (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

theorem tower_match_symm : matchSymmetric := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l
  exact matchSymmetricAt_holds (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A') (l := l)

end G
end PadicSections
