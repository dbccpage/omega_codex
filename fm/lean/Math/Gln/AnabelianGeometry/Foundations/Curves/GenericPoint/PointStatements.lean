import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open PadicSections.B

def PointIsValueAtPlace : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (A : Subalgebra k F) (χ : A →ₐ[k] k), (∃ a ∈ A, a ∉ Set.range (algebraMap k F)) →
      ∃ Q : HPlace k F, (∀ a ∈ A, a ∈ Q.1) ∧
        ∀ a : A, Q.1.valuation ((a : F) - algebraMap k F (χ a)) < 1

def NonInjectiveMapValuedInConstants : Prop :=
  ∀ (k F K₁ : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁],
    IsFunField k F → IsFunField k K₁ → ∀ (q : ℕ) (b : Fin q → F)
      (ψ : Algebra.adjoin k (Set.range b) →ₐ[k] K₁), ¬ Function.Injective ψ →
      ∃ χ : Algebra.adjoin k (Set.range b) →ₐ[k] k, ∀ a, ψ a = algebraMap k K₁ (χ a)

end G
end PadicSections
