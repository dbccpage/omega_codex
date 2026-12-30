import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def LinearFormBoundAttained : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ U : Submodule k₁ L, FiniteDimensional k₁ U →
      (∀ x ∈ U, x ∈ adjoinIntegralClosure (k₁ := k₁) z) → ∀ δ : L →ₗ[k₁] k₁,
      ∃ y ∈ U, y ∈ gaussIntegralFunctions O z ∧ ∀ x ∈ U, x ∈ gaussIntegralFunctions O z → ∃ c ∈ O, δ x = c * δ y

end G
end PadicSections
