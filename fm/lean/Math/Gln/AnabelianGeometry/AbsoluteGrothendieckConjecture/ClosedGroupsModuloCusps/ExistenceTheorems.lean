import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.ClassTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
variable (p : ℕ) [Fact p.Prime]

theorem closedModCusps_Ex : L0.ClosedGroupDataExist₂ p := closedSurfaceClasses_Ex p (AbsoluteGrothendieck.DepthThreeToAllJets.oneCuspSectionProperties_holds p)
theorem closedModCusps_one : L0.OneCaseStatement p := oneCuspOpenSubgroup_of_oneCuspSectionProperties p (AbsoluteGrothendieck.DepthThreeToAllJets.oneCuspSectionProperties_holds p)

end AbsoluteGrothendieck.ClosedSurfaceClasses
