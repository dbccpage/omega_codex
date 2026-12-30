import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.ModelSteps
import Gln.AbcConjecture.Foundations.JetTheory.DenseCore

open Filter Topology Fintype MeasureTheory
open scoped NNReal
noncomputable section
namespace PeriodBoundJetGap.Gap.Bn
open AbcFoundations HCone JetTheory

def Prof (p J a : ℕ) (ν : ℝ) (γ : ℕ → ℝ → ℝ≥0) : Prop := (∀ j, IsBoundedBorelProfile p (γ j)) ∧ ∀ j < J,
  (∀ μ, γ j μ = 0 ∨ γ j μ = 1 ∧ ((2 ^ j * a : ℕ) : ℝ) ≤ μ ∧ μ < 2 * (2 ^ j * a : ℕ)) ∧ ∫ μ, (γ j μ : ℝ) ∂logMeasure₂ p = ν
def JetGapDef1 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (c : Core W) (D : Digits c.W') (J a : ℕ) (ν : ℝ)
  (γ : ℕ → ℝ → ℝ≥0), 3 ≤ p → ν ≤ 1 → Prof p J a ν γ → ∃ B : Bnd W J a ν, ∀ j E, B.σ j E = c.inc (D.band (γ j) E)

end PeriodBoundJetGap.Gap.Bn
