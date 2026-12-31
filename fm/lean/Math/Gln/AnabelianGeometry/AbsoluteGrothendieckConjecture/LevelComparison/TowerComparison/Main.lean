import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.TowerComparison.VertexTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.TowerComparison.KernelComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.TowerExistence

namespace AbsoluteGrothendieck.LevelTreeComparison.TowerComparison₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Tw AbsoluteGrothendieck.LevelTreeComparison.Id
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem towerComparison_of_levelKernelGroups (hT : towerTransportTwoGroups p) (hNod : MarkedGraphOfGroups.NodalStatement p) (hPl : ProPCurveIsomorphisms.Plc_Cut p) (hQ : Quo_Cut p) (hL : LevelTrees p)
    (h1 : OneCaseStatement p) (hK : LevelKernelGroupsProperty p) (hD : InvertedEdgeVanishes p) (hF : Fld_Cut p) (hE : Eq_Cut p) (hI : Id_Cut p) :
    TowerComparison p :=
  towerComparison_of_vertexTowers p hT (fun hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA _ hN _ hV => hasMarkedTowerAction_of_mem_levelVertices hQ hL h1 hNod hPl hp hA hN hV)
    hL h1 hK hD hF hE hI

end
end AbsoluteGrothendieck.LevelTreeComparison.TowerComparison₂
