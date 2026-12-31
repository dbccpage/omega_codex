import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
def PoleCombinationSpan : Prop := ∀ (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L], IsAlgClosed κ → IsAlgClosed K → IsFunField κ F → IsFunField K L →
  PadicSections.V.IsConstantFieldExtension κ F K L → (∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) →
  ∀ g : L, (∀ W' : HPlace K L, 1 < W'.1.valuation g → ∃ W : HPlace κ F, W'.1.comap (algebraMap F L) = W.1) →
    g ∈ Submodule.span K (Set.range (algebraMap F L))
def ValuationOfIndependentSum : Prop := ∀ (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L], IsAlgClosed κ → IsFunField κ F →
  (∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) →
  ∀ (n : ℕ) (b : Fin n → K) (z : Fin n → F), LinearIndependent κ b →
  ∀ (W : HPlace κ F) (W' : HPlace K L), W'.1.comap (algebraMap F L) = W.1 → ∀ y : F,
    (W'.1.valuation (∑ i, algebraMap K L (b i) * algebraMap F L (z i)) ≤ W'.1.valuation (algebraMap F L y) ↔
      ∀ i, W.1.valuation (z i) ≤ W.1.valuation y)
end PadicSections.G.LocalCurveModels
