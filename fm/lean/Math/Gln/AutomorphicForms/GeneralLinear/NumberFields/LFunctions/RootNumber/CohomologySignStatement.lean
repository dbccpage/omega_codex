import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.Statement

open Filter

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.Local GeneralLinearForms.Link

def HasSign (a : ℕ → Multiset ℂ) : Prop := ∃ β μ ε d, ∃ (c : Nat.Primes →₀ ℝ) (F : ∀ p, LG p → ℂ), (∀ᶠ p : Nat.Primes in cofinite, β p = a p) ∧ (ε = 1 ∨ ε = -1) ∧
  (∀ p, Automorphic.IsChar d (F p) ∧ Means (F p) (β p) ∧ c p = artin (QuaternionForms.WeilGroup.inertia p) (F p) (β p)) ∧
  ∀ β' μ' N ε', (∀ᶠ p : Nat.Primes in cofinite, β' p = a p) → (HasRationalFunctionalEquation β' μ' N ε' ↔ β' = β ∧ μ' = μ ∧ N = (c.prod fun p x => ((p : ℕ) : ℝ) ^ x) ∧ ε' = ε)

def JoinSign : Prop := AllVarieties HasSign ∧ ∀ (K : Type) [Field K] [NumberField K], AllVarietiesOver K HasSign

end GeneralLinearForms.EpsilonFactors₂
