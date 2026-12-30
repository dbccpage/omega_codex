import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SectionReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.OpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.InnerAutomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.TowerInAlgebraicClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SectionPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SectionPart02

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem liftsDifferByInner_holds : liftsDifferByInner p k Q a b := liftsDifferByInner_of_towerGaloisCorrespondence p k Q a b (ga_holds₂ k Q)
theorem sec_holds : SurfaceTowerSectionProperty p Q a b :=
  sec_of p Q a b (openSubgroupsFiniteConstants_holds p) (liftsDifferByInner_holds p _ Q a b) (rep_of p _ Q) (towerMapsRestrictExtend_holds _ Q) (sa_main p) (hypothesesPassToEquivariantQuotient_holds p Q a b)
end ProPGrothendieck
