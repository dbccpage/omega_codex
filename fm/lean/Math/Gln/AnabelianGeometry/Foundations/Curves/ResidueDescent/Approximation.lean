import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
def ResidueApproximation₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
  (g : ∀ i, M.Fb i), ∃ a : F, ∀ i, a ∈ M.V i ∧ M.red i a = g i
end PadicSections.G.LocalCurveModels
