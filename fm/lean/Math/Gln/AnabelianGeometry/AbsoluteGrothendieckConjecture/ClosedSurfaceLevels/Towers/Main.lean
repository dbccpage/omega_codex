import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Towers.Existence

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Tw (tw_Tr tw_key tw_tr2)
end AbsoluteGrothendieck.ClosedGroupLevels.Tw

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tw_main : Quo_Cut p → LevelTrees p → OneCaseStatement p → TwistedConjugationAction p :=
  tw_of (tw_Tr p) (NodalSurfaceGroup.nodalTheoremClosed_holds p) (ProPCurveIsomorphisms.place_stabilisers_holds p)

end
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
