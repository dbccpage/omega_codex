import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.CurveOfTowerGeneral
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem fullTowerOfCompleteCurve_of_semilinearStable (hR : towerRepresentationExists p (Qb p) Q) (hL : towerMapsRestrictExtend (Qb p) Q) (hK : fullTowerSemilinearStable p Q a b) : fullTowerOfCompleteCurve p Q a b :=
  fullTowerOfCompleteCurve_of_semilinearStable_general p Q a b (ClosedSurfaceTowers.Cv.unramifiedQuotientGenusBound_holds p) (CurveSurfaceGroup.curveGroupExists_holds p) (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p) (CurveSurfaceGroup.w86_Sec p) hR hL hK
end ProPGrothendieck
