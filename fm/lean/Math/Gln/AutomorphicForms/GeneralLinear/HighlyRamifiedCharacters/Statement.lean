import Gln.AutomorphicForms.GeneralLinear.PeriodLemmas.FactorizableFunctions
import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.DividingOutZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.DeepCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.DirichletAnalysis Metric

def Dch (M j : ℕ) (χ : DirichletCharacter ℂ (M ^ (2 * j))) : Prop := χ.Even ∧ ∃ t : ℤ, IsCoprime t M ∧
  ∀ y : ℤ, χ (1 + M ^ j * y) = exp (2 * Real.pi * I * (t * y / M ^ j))
section
variable {k : Type} [Field k] [NumberField k]
def dc {m : ℕ} (χ : DirichletCharacter ℂ m) (v : Pl k) : ℂ := χ (Ideal.absNorm v.asIdeal)
def IsPlacesOverModulus (M : ℕ) (S : Finset (Pl k)) : Prop := 2 ≤ M ∧ ∀ v, v ∈ S ↔ (M : 𝓞 k) ∈ v.asIdeal
end
def St_ent : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (F F' : X → ℂ) (l : X → ℝ) (m σ₀ : ℝ), Measurable l → 0 ≤ m →
  (∀ σ ≥ σ₀, Integrable (fun x => F x * exp (σ * l x)) μ ∧ Integrable (fun x => F' x * exp (σ * l x)) μ) →
  (∀ ρ : ℝ → ℂ, Measurable ρ → (∃ σ ≥ σ₀, ∀ x, ‖ρ x‖ ≤ Real.exp (σ * x)) → (∃ σ ≥ σ₀, ∀ x, ‖ρ (-x)‖ * Real.exp (m * x) ≤ Real.exp (σ * x)) →
    ∫ x, F x * ρ (l x) ∂μ = ∫ x, F' x * (ρ (-l x) * exp (m * l x)) ∂μ) → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
  (∀ s : ℂ, σ₀ ≤ s.re → Z s = ∫ x, F x * exp (s * l x) ∂μ ∧ Z (m - s) = ∫ x, F' x * exp (s * l x) ∂μ) ∧
  ∀ σ ≥ σ₀, ∀ s : ℂ, ‖s‖ + m ≤ σ → ‖Z s‖ ≤ ∫ x, ‖F x‖ * Real.exp (σ * l x) ∂μ + ∫ x, ‖F' x‖ * Real.exp (σ * l x) ∂μ
def HighlyRamifiedCharacterFamily : Prop := ∀ M j : ℕ, 2 ≤ M → 2 ≤ j → ∃ J : Finset (DirichletCharacter ℂ (M ^ (2 * j))), J.Nonempty ∧ (∀ χ ∈ J, Dch M j χ) ∧
  ∀ x : ℤ, ¬ (M : ℤ) ^ (2 * j - 1) ∣ x - 1 → ¬ (M : ℤ) ^ (2 * j - 1) ∣ x + 1 → ∑ χ ∈ J, χ x = 0

end GeneralLinearForms.DeepCharacters
