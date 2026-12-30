import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
def DivisionOffDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ)
    (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (c : F), c ≠ 0 → X.ex c ∈ C.A →
  ∀ (k'' : FinitePadicSubfield l) (x : K), x ∈ C.A → (∀ j n, C.co x j n ∈ k''.1) → ∀ ε > (0 : ℝ), ∃ (x₀ : F) (y : K), y ∈ C.A ∧ ‖y‖ < ε ∧ x = X.ex x₀ + X.ex c * y
end PadicSections.G.LocalCurveModels.Q
