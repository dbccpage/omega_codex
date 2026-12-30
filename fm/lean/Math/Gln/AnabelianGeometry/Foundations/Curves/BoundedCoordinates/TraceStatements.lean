import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

def FiniteOverRationalSubfield : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (z : L),
    GrdSet (k₁ := k₁) p z → Module.Finite (IntermediateField.adjoin k₁ {z}) L

def TraceIntegralPolynomial : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ [Module.Finite (IntermediateField.adjoin k₁ {z}) L], ∀ b ∈ gaussIntegralClosure O z,
      ∃ P : Polynomial k₁, (∀ n, P.coeff n ∈ O) ∧
        ((Algebra.trace (IntermediateField.adjoin k₁ {z}) L b : IntermediateField.adjoin k₁ {z}) : L) =
          Polynomial.aeval z P

def TraceMatrixInvertible : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ [Module.Finite (IntermediateField.adjoin k₁ {z}) L],
    ∀ (d : ℕ) (e : Fin d → L),
      (∀ x ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ P : Fin d → Polynomial k₁, x = ∑ j, Polynomial.aeval z (P j) * e j) →
      (∀ P : Fin d → Polynomial k₁, ∑ j, Polynomial.aeval z (P j) * e j = 0 → ∀ j, P j = 0) →
      (∀ j, e j ∈ adjoinIntegralClosure (k₁ := k₁) z) →
      (Matrix.of fun j k => Algebra.trace (IntermediateField.adjoin k₁ {z}) L (e j * e k)).det ≠ 0

def GaussLemmaBoundedDenominator : Prop :=
  ∀ (k₁ : Type) [Field k₁] (O : ValuationSubring k₁) (Δ : Polynomial k₁), Δ ≠ 0 →
    (∀ n, Δ.coeff n ∈ O) → ∃ a₀ : O, a₀ ≠ 0 ∧ ∀ F : Polynomial k₁,
      (∀ n, (Δ * F).coeff n ∈ O) → ∀ n, (a₀ : k₁) * F.coeff n ∈ O

end G
end PadicSections
