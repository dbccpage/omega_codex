import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalIntertwining
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

def cfY {r : ℕ} (j : ℤ) (F : (Fin (r + 1) → ℂ) → ℂ) (β : Fin r → ℂ) : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Fin.cons (cexp (θ * I)) β) * cexp (-(j * θ * I))

def EvaluationsWithTiedConstants {k : Type} [Field k] [NumberField k] (v : Pl k) (S' : Finset (Pl k)) (a' : Sys k) (e : Pl k → ℂ) (ζ : ℂ) (Γ Γ' bR bL : ℂ → ℂ) (E₁ E₂ E₃ op j j' : ℂ → ℂ) (σ : ℝ) (K₀ : ℂ) : Prop :=
  Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧ Differentiable ℂ E₃ ∧ Differentiable ℂ op ∧ Differentiable ℂ j ∧ Differentiable ℂ j' ∧ op ≠ 0 ∧ ∃ C₁ C₂ C₃ C₄ C₅ C₆ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧ C₃ ≠ 0 ∧ C₄ ≠ 0 ∧ C₅ ≠ 0 ∧ C₆ ≠ 0 ∧ C₁ * C₆ = K₀ ^ 2 * (C₃ * C₄) ∧
  ∀ s : ℂ, σ < s.re → ∀ L L', LR S' a' e s L → LR S' (iv a') (fun u => (e u)⁻¹) s L' →
    E₁ s = C₁ * op s * L * bR s ∧ E₂ s = C₂ * j' s * op s * L * bR s ∧ E₃ s = C₃ * Γ' (ζ * (q v : ℂ) ^ (-(s - 1 / 2))) * op s * L * bR s ∧
    E₁ (1 - s) = C₄ * Γ (ζ⁻¹ * (q v : ℂ) ^ (-(s - 1 / 2))) * j s * op (1 - s) * L' * bL s ∧ E₂ (1 - s) = C₅ * Γ (ζ⁻¹ * (q v : ℂ) ^ (-(s - 1 / 2))) * op (1 - s) * L' * bL s ∧
    E₃ (1 - s) = C₆ * j s * op (1 - s) * L' * bL s

end GeneralLinearForms.LocalIntertwining
