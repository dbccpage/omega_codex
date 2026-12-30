import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
open NumberField Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
def EntireFunctionalEquationCriterion : Prop := ∀ (a₀ b₀ f g Q iG iG' ε M : ℂ → ℂ) (ι : Type) (E Λ Λ' : ι → ℂ → ℂ) (x₁ x₂ : ℝ),
  Differentiable ℂ a₀ → Differentiable ℂ b₀ → Differentiable ℂ f → Differentiable ℂ g → Differentiable ℂ Q →
  Differentiable ℂ iG → Differentiable ℂ iG' → Differentiable ℂ ε → Differentiable ℂ M → (∀ i, Differentiable ℂ (E i)) →
  (∀ i, Differentiable ℂ (Λ i)) → (∀ i, Differentiable ℂ (Λ' i)) → f ≠ 0 →
  (∀ i s, x₁ < s.re → iG s * Q s * E i s = f s * Λ i s) →
  (∀ i s, s.re < x₂ → iG' s * Q s * E i s = g (1 - s) * M s * Λ' i s) →
  (∀ s, f s * b₀ s = a₀ s * ε s * g (1 - s)) →
  ∀ i s, iG' s * a₀ s * ε s * Λ i s = iG s * b₀ s * M s * Λ' i s
def EulerProductNonvanishing : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (P : Pl k → Polynomial ℂ) (S : Finset (Pl k)) (C : ℝ) (n m : ℕ)
  (α : Pl k → Fin n → ℂ) (β : Pl k → Fin m → ℂ), (∀ v ∈ S, P v = 1) →
  (∀ v ∉ S, P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (β v) ∧ (∀ i, ‖α v i‖ ≤ SymplecticTransfer.qv v ^ C) ∧ ∀ j, ‖β v j‖ ≤ SymplecticTransfer.qv v ^ C) →
  ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∀ a, HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a → a ≠ 0
end RankinSelbergTheory.E5
