import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.Forms

noncomputable section

namespace PadicSections
namespace G

def ExistsValuationOverGauss : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∃ W : ValuationSubring L, GrdGauss O z W

def PolynomialMemGaussRingIff : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ P : Polynomial k₁,
      (Polynomial.aeval z P ∈ gaussIntegralFunctions O z ↔ ∀ n, P.coeff n ∈ O)

def MemGaussRingIffCharpolyCoeff : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ [Module.Finite (IntermediateField.adjoin k₁ {z}) L], ∀ y : L,
      (y ∈ gaussIntegralFunctions O z ↔ ∀ i, (((LinearMap.charpoly
        (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L y)).coeff i :
          IntermediateField.adjoin k₁ {z}) : L) ∈ gaussIntegralFunctions O z)

def CharpolyCoeffInCoordinates : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ [Module.Finite (IntermediateField.adjoin k₁ {z}) L],
    ∀ U : Submodule k₁ L, FiniteDimensional k₁ U →
      (∀ x ∈ U, x ∈ adjoinIntegralClosure (k₁ := k₁) z) →
      ∃ (r : ℕ) (φ : (Fin r → k₁) ≃ₗ[k₁] U) (D : ℕ) (Q : ℕ → ℕ → MvPolynomial (Fin r) k₁),
        (∀ i n, (Q i n).IsHomogeneous (Module.finrank (IntermediateField.adjoin k₁ {z}) L - i)) ∧
        ∀ (t : Fin r → k₁) (i : ℕ), (((LinearMap.charpoly
          (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L (φ t : L))).coeff i :
            IntermediateField.adjoin k₁ {z}) : L) =
          ∑ n ∈ Finset.range D, algebraMap k₁ L (MvPolynomial.eval t (Q i n)) * z ^ n

end G
end PadicSections
