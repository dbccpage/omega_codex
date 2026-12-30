import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open B

def DirichletBoxPowerProductBound : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
  ∀ (t : ℕ) (h : Fin t → F), (∀ i, h i ≠ 0) → ∀ de : ℚ, 0 < de →
  ∃ J : ℕ, ∀ (N : ℕ), 1 ≤ N → ∀ (ga : k), ga ≠ 0 → ∀ (e : Fin t → ℤ) (X : Finset (HPlace k F)),
    (∀ x ∈ X, ∀ i, x.1.valuation (h i) = 1 ∧ x.1.valuation (h i ^ N - 1) < 1) →
    (∀ x ∈ X, x.1.valuation (algebraMap k F ga * ∏ i, h i ^ e i - 1) < 1) →
    de * N ≤ X.card →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ ∃ c : k, c ≠ 0 ∧ ∃ m : Fin t → ℤ,
      ∏ i, h i ^ ((j : ℤ) * e i) = algebraMap k F c * (∏ i, h i ^ m i) ^ N

end G
end PadicSections
