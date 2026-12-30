import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

def ConstantExtensionDivisorMultiplicity : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
  ∀ T : B.HPlace ka K → Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
    (∀ x ∈ D.support, ∀ P, P ∈ T x ↔ constantExtensionPlaceOver x P.1) →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    ∃ E : B.HDiv (ClosureConstantField (K := K) p) (constantExtensionSubfield p K),
      B.IsDivOf (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) E ∧
      (∀ P ∈ E.support, ∃ x ∈ D.support, P ∈ T x) ∧ (∀ x ∈ D.support, ∀ P ∈ T x, E P = D x)

def FrobeniusQuotientIsUnit : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ ph : GK K, (∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka) →
  ∀ y : Cl K, y ≠ 0 → ∀ u : constantExtensionSubfield p K, (u : Cl K) * y ^ Nat.card ka = ph y →
  ∀ x : B.HPlace ka K, (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → below w = x.1 → w.valuation y = 1) →
  ∀ P : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
    constantExtensionPlaceOver x P.1 → P.1.valuation u = 1

def FrobeniusQuotientDivisorValueOne : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (et : GK K →* (Cl K)ˣ),
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → (∀ x ∈ M, below w ≠ x.1) → ∀ i, InertAt i w → et i = 1) →
  ∀ n : ℕ, 0 < n → ¬ p ∣ n → (∀ g, et g ^ n = 1) →
  ∀ ph : GK K, (∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka) →
  ∀ y : Cl K, y ≠ 0 → y ^ n ∈ constantExtensionSubfield p K → (∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g y = (et g : Cl K) * y) →
  ∀ u : constantExtensionSubfield p K, (u : Cl K) * y ^ Nat.card ka = ph y →
  ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
    (∀ v ∈ M, v.1.valuation (a - 1) < 1) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → (∃ x ∈ D.support, below w = x.1) → w.valuation y = 1) →
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  ∀ U : B.HDiv (ClosureConstantField (K := K) p) (constantExtensionSubfield p K), B.IsDivOf (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) u U →
    PadicSections.V.IsValueOnDivisor (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) U 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
