import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set Metric
open scoped NNReal ENNReal Topology Classical

noncomputable section
namespace GeneralLinearForms.DirichletAnalysis
open GeneralLinearForms.SatakeSystemBackground

def St_fac : Prop := ∀ (A : ℂ → ℂ) (s : ℂ) (T : Finset ℂ), Differentiable ℂ A → A s ≠ 0 →
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, A w = g w * ∏ ρ ∈ T, (w - ρ) ^ Z A ρ) ∧ ∀ ρ ∈ T, g ρ ≠ 0

end GeneralLinearForms.DirichletAnalysis
