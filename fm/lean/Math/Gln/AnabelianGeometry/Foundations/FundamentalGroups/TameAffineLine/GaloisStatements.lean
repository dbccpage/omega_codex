import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.HurwitzStatementAlgebraic

noncomputable section

namespace PadicSections
namespace G

open B V

def KrullClosedSubgroupSeparation : Prop :=
  ∀ (K : Type) [Field K] (N : Subgroup (HE.GK K)), IsClosed (N : Set (HE.GK K)) →
    ∀ g : HE.GK K, g ∉ N →
      ∃ α : HE.Cl K, IsSeparable K α ∧ (∀ h ∈ N, h α = α) ∧ g α ≠ α

def ValuationRingConjugacy : Prop :=
  ∀ (K : Type) [Field K] (w₁ w₂ : ValuationSubring (HE.Cl K)),
    w₁.comap (algebraMap K (HE.Cl K)) = w₂.comap (algebraMap K (HE.Cl K)) →
    ∃ σ : HE.GK K, ∀ a, σ a ∈ w₂ ↔ a ∈ w₁

def UniquePoleValuationRing : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (v₁ v₂ : ValuationSubring (RatFunc F)),
    1 < v₁.valuation RatFunc.X → 1 < v₂.valuation RatFunc.X → v₁ = v₂

def RamificationFromInertia : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (F' Ω : Type) [Field F'] [Field Ω] [Algebra k F'] [Algebra (RatFunc k) F']
    [IsScalarTower k (RatFunc k) F'] [FiniteDimensional (RatFunc k) F']
    [Algebra.IsSeparable (RatFunc k) F'] [Algebra F' Ω] [Algebra (RatFunc k) Ω]
    [IsScalarTower (RatFunc k) F' Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω]
    (w : ValuationSubring Ω) (V' : HPlace k F') (V : HPlace k (RatFunc k)),
    w.comap (algebraMap F' Ω) = V'.1 → V'.1.comap (algebraMap (RatFunc k) F') = V.1 →
    ∃ e : ℕ, LiesOverWithRamificationIndex V' V e ∧ 0 < e ∧
      ((∀ σ : Ω ≃ₐ[RatFunc k] Ω, (∀ a, σ a ∈ w ↔ a ∈ w) →
          (∀ a ∈ w, w.valuation (σ a - a) < 1) →
          ∀ x : F', σ (algebraMap F' Ω x) = algebraMap F' Ω x) → e = 1) ∧
      ((∀ σ : Ω ≃ₐ[RatFunc k] Ω, (∀ a, σ a ∈ w ↔ a ∈ w) →
          (∀ a ∈ w, w.valuation (σ a - a) < 1) →
          (∀ a : Ω, a ≠ 0 → w.valuation (σ a * a⁻¹ - 1) < 1) →
          ∀ x : F', σ (algebraMap F' Ω x) = algebraMap F' Ω x) → ¬ p ∣ e)

end G
end PadicSections
