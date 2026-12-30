import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.Transport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves

namespace AbsoluteGrothendieck.LevelTreeComparison.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tw_Tr : towerTransportTwoGroups p := tw_tr2 ProfiniteSurfaceGroupLocal.curve_group_quotient_holds (CurveSurfaceGroup.curveGroupExists_holds p) (CurveSurfaceGroup.w86_Sec p) (CurveSurfaceGroup.w86_Rho p) (ProPCurveIsomorphisms.place_stabilisers_holds p)
  (fun M _ _ _ _ _ => ClassGroupPTorsion.unramifiedQuotientGenusBound_holds₃ p (L0.Qb p) M) (ProPCurveIsomorphisms.groupIsoFromFieldIsoPosCusps_holds p)
theorem tw_main : Quo_Cut p → LevelTrees p → OneCaseStatement p → TwistedConjugationAction p :=
  tw_of (tw_Tr p) (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p) (ProPCurveIsomorphisms.place_stabilisers_holds p)

end
end AbsoluteGrothendieck.LevelTreeComparison.Tw
