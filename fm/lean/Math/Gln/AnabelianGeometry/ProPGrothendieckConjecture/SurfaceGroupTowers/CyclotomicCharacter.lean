import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Section
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.CyclotomicCharacterReduction

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem chi_holds₂ : CyclotomicActionOnSurfaceTower p Q a b := chi_of p Q a b (openSubgroupsFiniteConstants_holds p) (liftsDifferByInner_holds p _ Q a b) (sec_holds p Q a b)
end ProPGrothendieck
