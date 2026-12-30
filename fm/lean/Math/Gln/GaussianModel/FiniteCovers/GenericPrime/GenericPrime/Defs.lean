import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Defs
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Main

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag ProbabilityTheory Cost Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P) (Box : GaussianInt → L.SubspaceFlag)

structure AreBoxes (R η : ℝ) (F : Z → L.SubspaceFlag) : Prop where
  constW (z) : (F z).In P.ConstW
  law : ∀ z ∈ T.zone R, ∃ v, (F z).law = gaussianReal 0 v ∧ |(v : ℝ) - 1| ≤ η
  gate : ∀ z ∈ T.zone R, ∃ τ ∈ P.Gate, ∀ y ∈ T.zone R, ∀ g : GaussianInt, T.χ z = T.χ y * g → dist (τ • Box g) (F y) ≤ η

structure AreStandard (A : ℕ) (R u : ℝ) : Prop where
  constW (g) : (Box g).In P.ConstW
  small (g : GaussianInt) : g ≠ 0 → log ‖(g : ℂ)‖ ≤ u → dist (Box g) (Box 1) ≤ u⁻¹
  le : R ≤ u ^ A
  low : ∃ F, Fine R (u ^ A) F ∧ AreBoxes T Box R u⁻¹ F

end FiniteCoverTheory.Generic
