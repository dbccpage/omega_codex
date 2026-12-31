import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def HtE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ τ : Ω, Transcendental k τ → ∀ y : T.M, IsAlgebraicOverSimpleExtension k T τ y →
    (∃ x, IsHt k T τ y x) ∧ (∀ x x', IsHt k T τ y x → IsHt k T τ y x' → x = x') ∧
      ∀ x, IsHt k T τ y x → 0 ≤ x

def HtO : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ τ : Ω, Transcendental k τ → ∀ y y' : T.M, IsAlgebraicOverSimpleExtension k T τ y → IsAlgebraicOverSimpleExtension k T τ y' → IsAlgebraicOverSimpleExtension k T τ (y + y') ∧ IsAlgebraicOverSimpleExtension k T τ (y - y')

def HtZ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ τ : Ω, Transcendental k τ → ∀ y : T.M, IsAlgebraicOverSimpleExtension k T τ y → IsHt k T τ y 0 → T.fl y ≤ k0 K k Ω

def HtL : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ τ : Ω, Transcendental k τ → ∀ y y' : T.M, IsAlgebraicOverSimpleExtension k T τ y → IsAlgebraicOverSimpleExtension k T τ y' → y - y' ∈ T.Λ → ∀ x, IsHt k T τ y x → IsHt k T τ y' x

def HtP : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ τ : Ω, Transcendental k τ → ∀ y y' : T.M, IsAlgebraicOverSimpleExtension k T τ y → IsAlgebraicOverSimpleExtension k T τ y' → ∀ a b c d : ℚ, IsHt k T τ (y + y') a →
    IsHt k T τ (y - y') b → IsHt k T τ y c → IsHt k T τ y' d → a + b = 2 * c + 2 * d

def HtI : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ τ : Ω, Transcendental k τ → ∀ y : T.M, IsAlgebraicOverSimpleExtension k T τ y → ∀ x, IsHt k T τ y x →
    ∀ E : IntermediateField k Ω, IsFunField k E → τ ∈ E → (∀ a ∈ T.fl y, a ∈ E) →
      ∃ z : ℤ, x * (IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E : ℚ) = z

end PadicSections.G.ZarhinThetaJacobians
