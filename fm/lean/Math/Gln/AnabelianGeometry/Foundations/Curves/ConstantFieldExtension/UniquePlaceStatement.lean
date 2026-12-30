import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
def UniquePlaceOver : Prop := ∀ (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L], IsAlgClosed κ → IsFunField κ F → PadicSections.V.IsConstantFieldExtension κ F K L →
  (∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) → ∀ W : HPlace κ F,
  (∀ W₁ W₂ : HPlace K L, W₁.1.comap (algebraMap F L) = W.1 → W₂.1.comap (algebraMap F L) = W.1 → W₁ = W₂) ∧
  ∀ W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1 → ∀ t, IsUnif W t → IsUnif W' (algebraMap F L t)
end PadicSections.G.LocalCurveModels
