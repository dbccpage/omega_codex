import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Section
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.StabilityReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.KernelStability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.CurveOfTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.CharacterOnCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Example

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem ine_holds₂ : PadicInertiaDescription p := ine_holds_inertia p
theorem sta_holds : SurfaceTowerSolutionStable p Q a b := surfaceTowerSolutionStable_of_fullTowerH2Character p Q a b (openSubgroupsFiniteConstants_holds p) (liftsDifferByInner_holds p _ Q a b) (rep_of p _ Q) (towerMapsRestrictExtend_holds _ Q)
  (fullTowerSemilinearStable_of p Q a b (rep_of p _ Q)) (fullTowerH2Character_of p Q a b (openSubgroupsFiniteConstants_holds p) (liftsDifferByInner_holds p _ Q a b) (rep_of p _ Q)
    (fullTowerOfCompleteCurve_of_semilinearStable p Q a b (rep_of p _ Q) (towerMapsRestrictExtend_holds _ Q) (fullTowerSemilinearStable_of p Q a b (rep_of p _ Q))))
theorem surfaceGroupTowerExample_holds : surfaceGroupTowerExample p := mem_of p (fun Q _ _ _ _ _ _ _ a b => sta_holds p Q a b) (ine_holds₂ p)
end ProPGrothendieck
