import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.MainFromForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Main

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem formFamilyNatural_holds : formFamilyNatural p Q a b :=
  fam_of p Q a b (differential_forms_all_statements p).1 (differential_forms_all_statements p).2.2.1 (differential_forms_all_statements p).2.2.2.1 (differential_forms_all_statements p).2.2.2.2.1 (differential_forms_all_statements p).2.2.2.2.2
theorem loc_holds_surface : PadicSurfaceTowerHasSolution p Q a b := localTheorem_of_formFamilyNatural p Q a b (formFamilyNatural_holds p Q a b)
theorem unq_holds_surface : SurfaceTowerSolutionUnique p k Q a b := unq_of_formFamilyNatural p k Q a b (formFamilyNatural_holds p Q a b)
theorem surfaceTower_statements : PadicInertiaDescription p ∧ SurfaceTowerSectionProperty p Q a b ∧ CyclotomicActionOnSurfaceTower p Q a b ∧ SurfaceTowerSolutionStable p Q a b ∧ PadicSurfaceTowerHasSolution p Q a b ∧ SurfaceTowerSolutionUnique p k Q a b ∧ SurfaceTowerUniqueMorphism p Q a b :=
  ⟨ine_holds₂ p, sec_holds p Q a b, chi_holds₂ p Q a b, sta_holds p Q a b, loc_holds_surface p Q a b, unq_holds_surface p k Q a b, iso_holds_surface p Q a b⟩
end ProPGrothendieck
