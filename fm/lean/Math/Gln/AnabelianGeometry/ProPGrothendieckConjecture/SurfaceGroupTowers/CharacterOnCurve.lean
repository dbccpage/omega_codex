import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.CharacterOnCurveGeneral
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.ActionOnForm

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem fullTowerH2Character_of (hO : openSubgroupsFiniteConstants p) (hI : liftsDifferByInner p (Qb p) Q a b) (hR : towerRepresentationExists p (Qb p) Q) (hC : fullTowerOfCompleteCurve p Q a b) : fullTowerH2Character p Q a b :=
  fullTowerH2Character_of_fullTowerOfCompleteCurve p Q a b (ClosedSurfaceTowers.Cv.unramifiedSurfaceGroup_h2 p) hO hI hR hC
end ProPGrothendieck
