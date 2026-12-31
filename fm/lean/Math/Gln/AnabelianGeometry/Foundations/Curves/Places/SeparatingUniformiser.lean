import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

def UniformiserSeparating : Prop := ∀ (l : ℕ) (κ F : Type) [Field κ] [Field F] [Algebra κ F], l.Prime → CharP κ l → IsAlgClosed κ →
  IsFunField κ F → ∀ (w : HPlace κ F) (t : F), IsUnif w t → Algebra.IsSeparable κ⟮t⟯ F
end PadicSections.G.LocalCurveModels
