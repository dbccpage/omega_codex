import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.LatticeStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def IntegralClosurePolynomialBasis : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∃ (d : ℕ) (e : Fin d → L), (∀ j, e j ∈ gaussIntegralClosure O z) ∧
      (∀ x ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ P : Fin d → Polynomial k₁, x = ∑ j, Polynomial.aeval z (P j) * e j) ∧
      ∀ P : Fin d → Polynomial k₁, ∑ j, Polynomial.aeval z (P j) * e j = 0 → ∀ j, P j = 0

def IntegralBasisBoundedCoordinates : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ (d : ℕ) (e : Fin d → L), (∀ j, e j ∈ gaussIntegralClosure O z) →
      (∀ x ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ P : Fin d → Polynomial k₁, x = ∑ j, Polynomial.aeval z (P j) * e j) →
      (∀ P : Fin d → Polynomial k₁, ∑ j, Polynomial.aeval z (P j) * e j = 0 → ∀ j, P j = 0) →
      ∃ a₀ : O, a₀ ≠ 0 ∧ ∀ P : Fin d → Polynomial k₁, ∑ j, Polynomial.aeval z (P j) * e j ∈ gaussIntegralClosure O z →
        ∀ j n, (a₀ : k₁) * (P j).coeff n ∈ O

end G
end PadicSections
