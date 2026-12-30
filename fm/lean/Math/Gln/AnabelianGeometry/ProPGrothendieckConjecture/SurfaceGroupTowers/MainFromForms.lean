import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.MainWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Family

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem localTheorem_and_solutionUnique_of_forms (hK : KeyPointsOfMetabelianJets p) (hF : FormsSpanStatement p) (hC : FormDimensionCount p) (hN : FormMapNatural p) (hT : TOW p) : PadicSurfaceTowerHasSolution p Q a b ∧ SurfaceTowerSolutionUnique p k Q a b :=
  (surfaceTower_statements_without_forms p k Q a b).2.2.2.2.2 (fam_of p Q a b hK hF hC hN hT)
end ProPGrothendieck
