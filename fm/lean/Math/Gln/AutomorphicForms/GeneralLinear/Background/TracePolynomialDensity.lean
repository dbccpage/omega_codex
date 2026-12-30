import Gln.AutomorphicForms.GeneralLinear.Background.RefinedMultiplicityOne

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.DirichletMeans

def TracePolynomialDichotomy : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)), ProductsExactOff S → ∀ (r : ℕ) (f : Fin r → Form k) (a : Fin r → Pl k → Multiset ℂ),
  (∀ i, Par (f i) S (a i) ∧ ∀ v ∉ S, ∀ z ∈ a i v, ‖z‖ = 1) → ∀ (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) (p : Pl k → ℂ) (M : ℝ),
  (∀ v, p v = MvPolynomial.aeval (Sum.elim (fun i => (a i v).sum) fun i => conj (a i v).sum) P) → (∀ v ∉ S, ‖p v‖ ≤ M) →
  (∀ v ∉ S, p v = 0) ∨ ∀ ε > 0, ∀ᶠ σ in 𝓝[>] (1 : ℝ), 1 / M ^ 2 - ε ≤ (mean S (fun v => if p v = 0 then 0 else 1) σ).re

end GeneralLinearForms.SatakeSystemBackground
