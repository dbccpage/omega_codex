import Gln.GaussianModel.Foundations.Zeros.AnalyticHypotheses

noncomputable section
namespace FiniteCoverTheory.Diffusion
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set

variable {Z : Flow}

def Explicit (S : Spectrum Z) (κ : Measure Z) : Prop := ∀ A ∈ flowTestFunctions Z, (∃ C, ∀ z, |A z| ≤ C * dist z 1 ^ 2) →
  Integrable A κ ∧ mass A + comass A - ∫ z, A z ∂κ - 2 * S.τ A = 0

def Steep (𝓔 : Energy Z) : Prop := ∀ ε > 0, ∃ s ∈ Ioc (0 : ℝ) 2⁻¹, ∃ m > 0, ∃ (n : ℕ) (χ : Fin n → Z → ℝ),
  (∀ j, 𝓔.Fin (χ j) ∧ ∀ z, χ j z ≠ 0 → |Z.pos z| ≤ 1) ∧ ∑ j, (𝓔.E (χ j) + ∫ z, χ j z ^ 2) ≤ ε * m ∧
    ∀ x, s / 4 ≤ dist x 1 → dist x 1 ≤ s → m * s ^ 2 ≤ ∑ j, ∫ z, (χ j (z * x) - χ j z) ^ 2

end FiniteCoverTheory.Diffusion
