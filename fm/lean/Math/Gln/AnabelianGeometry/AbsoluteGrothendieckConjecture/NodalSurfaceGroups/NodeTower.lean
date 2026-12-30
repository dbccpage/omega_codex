import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.Main

namespace AbsoluteGrothendieck.NodalSurfaceGroup
variable (p : ℕ) [Fact p.Prime]

theorem nodeGivesBranchPoint_holds : ClosedSurfaceTowers.N.NodalStatement p := NodeTowers.tow_of (nodalTheoremClosed_holds p)

end AbsoluteGrothendieck.NodalSurfaceGroup
