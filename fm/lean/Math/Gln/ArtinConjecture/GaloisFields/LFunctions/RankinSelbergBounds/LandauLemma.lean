import Mathlib
set_option autoImplicit false
open Complex Metric
noncomputable section
namespace ArtinGalois.LandauGramTools
def LandauLogDerivative : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (z₀ : ℂ) (r M : ℝ), 0 < r →
    AnalyticOnNhd ℂ f (Metric.closedBall z₀ r) → f z₀ ≠ 0 →
    (∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ M * ‖f z₀‖) →
    ∃ (ρs : Multiset ℂ) (g : ℂ → ℂ), (∀ ρ ∈ ρs, ‖ρ - z₀‖ ≤ r / 2) ∧ (ρs.card : ℝ) ≤ C * Real.log M ∧
      AnalyticOnNhd ℂ g (Metric.closedBall z₀ (r / 2)) ∧
      (∀ z ∈ Metric.closedBall z₀ (r / 2), g z ≠ 0 ∧ f z = (ρs.map fun ρ => z - ρ).prod * g z) ∧
      ∀ z ∈ Metric.closedBall z₀ (r / 4), ‖deriv g z / g z‖ ≤ C * Real.log M / r
def GramEntry : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (h : ℂ → ℂ) (a B x δ : ℝ), Differentiable ℂ h →
    (∀ z : ℂ, 0 < z.re → h z ≠ 0) → 0 < a →
    (∀ z ∈ Metric.closedBall (a : ℂ) (4 * a), ‖h z‖ ≤ Real.exp B * ‖h a‖) →
    0 < x → x ≤ a → 0 < δ → δ ≤ 1 / 2 →
    ∃ ρs : Multiset ℂ, (∀ ρ ∈ ρs, ‖ρ‖ ≤ δ * x) ∧
      (∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.closedBall 0 (δ * x)) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) (δ * x), g z ≠ 0 ∧ h z = (ρs.map fun ρ => z - ρ).prod * g z) ∧
      -(x * (logDeriv h x).re) ≤ -((ρs.card : ℝ) * (1 - δ) / (1 + δ) ^ 2) + C * x * B / a
def GramEntryOfLandau : Prop := LandauLogDerivative → GramEntry
end ArtinGalois.LandauGramTools
