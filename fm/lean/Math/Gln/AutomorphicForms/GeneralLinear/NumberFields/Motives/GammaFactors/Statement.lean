import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Statement
import Gln.GaussianModel.Arakelov.Statement.Hodge

open Filter Complex ComplexConjugate Arakelov.Statement

namespace GeneralLinearForms.Link
open LanglandsGroupStatements

def IsHodge (X : GaussianVarieties.Factor) (n : ℕ) (χ : WeilReal → ℂ) : Prop := ∃ (b : ℕ) (cls : DiffForm X n →ₗ[ℂ] Fin b → ℂ) (A : WeilReal → Module.End ℂ (Fin b → ℂ)),
  Submodule.span ℂ {cls α | (α) (p) (q) (_ : IsPure p q α)} = ⊤ ∧ (∀ α, IsForm α → (∀ x v, Tangent x v → α x v = 0) → cls α = 0) ∧
  (∀ m (e : m + 1 = n) (α : DiffForm X m), IsForm α → cls (e ▸ (extDeriv α : DiffForm X (m + 1))) = 0) ∧ (∀ w, χ w = (A w).trace ℂ _) ∧
  ∀ p q α, IsPure p q α → ∀ (w : WeilReal) (z : ℂ), (w.1.val = ⟨z.re, z.im, 0, 0⟩ → A w (cls α) = ((z / ‖z‖) ^ p * conj (z / ‖z‖) ^ q) • cls α) ∧
    (w.1.val = ⟨0, 0, z.re, z.im⟩ → ∀ β, (∀ x v, β x v = α (star x) (star v)) → A w (cls α) = ((z / ‖z‖) ^ p * conj (z / ‖z‖) ^ q * I ^ n) • cls β)

def HodgeFactors : Prop := ∀ (X : GaussianVarieties.Factor) N α, Counts X.d X.c X.eqs N α → ∀ j ≤ 2 * X.d, ∃ (β : Nat.Primes → Multiset ℂ) (χ : WeilReal → ℂ) (μ : Multiset ℂ),
  (∀ᶠ p : Nat.Primes in cofinite, β p = normalised α j p) ∧ (∀ p, χ 1 = (β p).card ∧ ∀ z ∈ β p, ‖z‖ = 1) ∧ IsHodge X j χ ∧ HasShifts χ μ ∧ Nonempty (Completion β μ)

end GeneralLinearForms.Link
