import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.FrobeniusReduction
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

def constantExtensionSubfield (p : ℕ) (K : Type) [Field K] : Subfield (Cl K) :=
  Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)))

theorem constantExtensionSubfield_k (p : ℕ) (K : Type) [Field K] : ClosureConstantField (K := K) p ≤ constantExtensionSubfield p K :=
  fun _ h => Subfield.subset_closure (Or.inr h)

theorem constantExtensionSubfield_K {p : ℕ} {K : Type} [Field K] (a : K) : algebraMap K (Cl K) a ∈ constantExtensionSubfield p K :=
  Subfield.subset_closure (Or.inl ⟨a, rfl⟩)

def constantExtensionPlaceOver {p : ℕ} {ka K : Type} [Field ka] [Field K] [Algebra ka K] (x : B.HPlace ka K)
    (P : ValuationSubring (constantExtensionSubfield p K)) : Prop :=
  ∀ a : K, (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) ∈ P ↔ a ∈ x.1

def TameCharacterIsKummer : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (et : GK K →* (Cl K)ˣ), IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
  ∀ n : ℕ, 0 < n → ¬ p ∣ n → (∀ g, et g ^ n = 1) →
    ∃ y : Cl K, y ≠ 0 ∧ y ^ n ∈ constantExtensionSubfield p K ∧ ∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g y = (et g : Cl K) * y

def KummerRootUnitAfterScaling : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (et : GK K →* (Cl K)ˣ),
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → (∀ x ∈ M, below w ≠ x.1) → ∀ i, InertAt i w → et i = 1) →
  ∀ n : ℕ, 0 < n → ¬ p ∣ n → (∀ g, et g ^ n = 1) →
  ∀ y : Cl K, y ≠ 0 → y ^ n ∈ constantExtensionSubfield p K → (∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g y = (et g : Cl K) * y) →
  ∀ S : Finset (B.HPlace ka K), (∀ x ∈ S, x ∉ M) →
    ∃ b ∈ constantExtensionSubfield p K, b ≠ 0 ∧ ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → (∃ x ∈ S, below w = x.1) →
      w.valuation (y * b) = 1

def FrobeniusQuotientMemConstantExt : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (et : GK K →* (Cl K)ˣ), ∀ n : ℕ, 0 < n → ¬ p ∣ n → (∀ g, et g ^ n = 1) →
  ∀ ph : GK K, (∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka) →
  ∀ y : Cl K, y ≠ 0 → y ^ n ∈ constantExtensionSubfield p K → (∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g y = (et g : Cl K) * y) →
    ph y / y ^ Nat.card ka ∈ constantExtensionSubfield p K

def ConstantExtensionPlacesOverFinite : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ x : B.HPlace ka K, ∃ T : Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
    ∀ P, P ∈ T ↔ constantExtensionPlaceOver x P.1

def TameCharacterFrobeniusValue : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (et : GK K →* (Cl K)ˣ), ∀ n : ℕ, 0 < n → ¬ p ∣ n → (∀ g, et g ^ n = 1) →
  ∀ ph : GK K, (∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka) →
  ∀ y : Cl K, y ≠ 0 → y ^ n ∈ constantExtensionSubfield p K → (∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g y = (et g : Cl K) * y) →
  ∀ u : constantExtensionSubfield p K, (u : Cl K) * y ^ Nat.card ka = ph y →
  ∀ x : B.HPlace ka K, (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → below w = x.1 → w.valuation y = 1) →
  ∀ g : GK K, g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) → IsFrobeniusOverPlace x (g * ph ^ x.deg) →
  ∀ (T : Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))),
    (∀ P, P ∈ T ↔ constantExtensionPlaceOver x P.1) →
  ∀ c : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) → ClosureConstantField (K := K) p,
    (∀ P ∈ T, letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); PadicSections.V.IsValueAtPlace P u (c P)) →
    (et g : Cl K) ^ Nat.card ka * ∏ P ∈ T, (c P : Cl K) = 1

def FrobeniusQuotientWeilReciprocity : Prop :=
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
  ∀ T : B.HPlace ka K → Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
    (∀ x ∈ D.support, ∀ P, P ∈ T x ↔ constantExtensionPlaceOver x P.1) →
  ∀ c : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) → ClosureConstantField (K := K) p,
    (∀ x ∈ D.support, ∀ P ∈ T x, letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); PadicSections.V.IsValueAtPlace P u (c P)) →
    ∏ x ∈ D.support, (∏ P ∈ T x, (c P : Cl K)) ^ D x = 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
