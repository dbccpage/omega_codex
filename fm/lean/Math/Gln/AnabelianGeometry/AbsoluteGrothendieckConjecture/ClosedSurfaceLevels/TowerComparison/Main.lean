import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.TowerComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.TowerComparison.VertexTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.TowerComparison.Kernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Towers.Existence

namespace AbsoluteGrothendieck.ClosedGroupLevels.TowerComparison₃
end AbsoluteGrothendieck.ClosedGroupLevels.TowerComparison₃

namespace AbsoluteGrothendieck.ClosedGroupLevels.TowerComparison₃
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Tw AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem towerComparison_of_levelKernelGroups₂ (hT : towerTransportTwoGroups p) (hNod : NodalSurfaceGroup.NodalTheoremClosed p) (hPl : ProPCurveIsomorphisms.Plc_Cut p) (hQ : Quo_Cut p) (hL : LevelTrees p)
    (h1 : OneCaseStatement p) (hK : LevelKernelGroupsStatement p) (hD : InvertedEdgeVanishes p) (hF : Fld_Cut p) (hE : Eq_Cut p) (hI : Id_Cut p) :
    TowerComparison p :=
  towerComparison_of_vertex_towers p hT (fun hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA _ hN _ hV => hasMarkedTowerAction_of_mem_levelVertices₂ hQ hL h1 hNod hPl hp hA hN hV)
    hL h1 hK hD hF hE hI

end
end AbsoluteGrothendieck.ClosedGroupLevels.TowerComparison₃
