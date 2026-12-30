import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Statements
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
def ExistsSeparatingTranscendental : Prop := ∀ (κ F : Type) [Field κ] [Field F] [Algebra κ F], IsAlgClosed κ → IsFunField κ F →
  ∃ s : F, Transcendental κ s ∧ FiniteDimensional (IntermediateField.adjoin κ ({s} : Set F)) F ∧
    Algebra.IsSeparable (IntermediateField.adjoin κ ({s} : Set F)) F
def IntegralMultiplierIntoSpan : Prop := ∀ (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L], IsAlgClosed κ → IsAlgClosed K → IsFunField κ F → IsFunField K L →
  PadicSections.V.IsConstantFieldExtension κ F K L → (∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) →
  ∀ s : F, Transcendental κ s → FiniteDimensional (IntermediateField.adjoin κ ({s} : Set F)) F →
    Algebra.IsSeparable (IntermediateField.adjoin κ ({s} : Set F)) F →
  ∃ e : F, e ≠ 0 ∧ ∀ x : L, IsIntegral (Algebra.adjoin K ({algebraMap F L s} : Set L)) x →
    algebraMap F L e * x ∈ Submodule.span K (Set.range (algebraMap F L))
def PoleClearingMultiplier : Prop := ∀ (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L], IsAlgClosed κ → IsAlgClosed K → IsFunField κ F → IsFunField K L →
  (∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) →
  ∀ s : F, Transcendental κ s → ∀ g : L,
  (∀ W' : HPlace K L, 1 < W'.1.valuation g → ∃ W : HPlace κ F, W'.1.comap (algebraMap F L) = W.1) →
  ∃ q : F, q ≠ 0 ∧ IsIntegral (Algebra.adjoin K ({algebraMap F L s} : Set L)) (algebraMap F L q * g)
end PadicSections.G.LocalCurveModels
