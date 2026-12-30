import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Stability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.CyclotomicCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Isomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Uniqueness

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem localTheorem_of_formFamilyNatural (hF : formFamilyNatural p Q a b) : PadicSurfaceTowerHasSolution p Q a b :=
  loc_of p Q a b (chi_holds₂ p Q a b) (sec_holds p Q a b) hF (gal_holds p _ Q a b) (ram_holds p _ Q a b)
theorem unq_of_formFamilyNatural (hF : formFamilyNatural p Q a b) : SurfaceTowerSolutionUnique p k Q a b := towerUniqueness_of_gluing p k Q a b (sta_holds p Q a b) (sec_holds p Q a b) hF
  (gal_holds p _ Q a b) (ram_holds p _ Q a b) (ful_holds _ Q) (bcx_holds k _ Q) (solutionAscendsConstantExtension_holds k _ Q) (glu_holds₂ k _ Q)
theorem surfaceTower_statements_without_forms : PadicInertiaDescription p ∧ SurfaceTowerSectionProperty p Q a b ∧ CyclotomicActionOnSurfaceTower p Q a b ∧ SurfaceTowerSolutionStable p Q a b ∧ SurfaceTowerUniqueMorphism p Q a b ∧ (formFamilyNatural p Q a b → PadicSurfaceTowerHasSolution p Q a b ∧ SurfaceTowerSolutionUnique p k Q a b) :=
  ⟨ine_holds₂ p, sec_holds p Q a b, chi_holds₂ p Q a b, sta_holds p Q a b, iso_holds_surface p Q a b, fun h => ⟨localTheorem_of_formFamilyNatural p Q a b h, unq_of_formFamilyNatural p k Q a b h⟩⟩
end ProPGrothendieck
