import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.SingleFieldStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def CartierKernelExact : Prop :=
  ∀ (p : ℕ) (k E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field E] [Algebra k E],
    p.Prime → IsFunField k E → ∀ C : KaehlerDifferential k E →+ KaehlerDifferential k E,
    IsCartier p C → ∀ ω, C ω = 0 ↔ ∃ w : E, ω = dd (k := k) w

def KummerTowerPowerBasis : Prop :=
  ∀ (p l a : ℕ) (k F E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E]
    [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → p ≠ 2 → l.Prime → l ≠ p → p < l ^ a →
    IsFunField k F → IsFunField k E₁ → IsFunField k E →
    ∀ c : KummerCyclicCover (k := k) (F := E₁) l E, Algebra.adjoin F {c.f} = ⊤ →
    ∀ f : F, c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f →
    ∀ A B D : HDiv k F, IsReducedPair A B → IsDivOf k F f (A - B + ((l ^ a : ℕ) : ℤ) • D) →
      Module.finrank F E₁ = l ^ (a - 1) ∧
      (∀ h : E₁, ∃ u : ℕ → F,
        h = ∑ m ∈ Finset.range (l ^ (a - 1)), algebraMap F E₁ (u m) * c.f ^ m) ∧
      (∀ w : E, ∃ u : ℕ → F,
        w = ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j) ∧
      (∀ u : ℕ → F,
        ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j = 0 →
          ∀ j < l ^ a, u j = 0)

def KummerAutomorphismExists : Prop :=
  ∀ (p l a : ℕ) (k F E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E]
    [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → p ≠ 2 → l.Prime → l ≠ p → p < l ^ a →
    IsFunField k F → IsFunField k E₁ → IsFunField k E →
    ∀ c : KummerCyclicCover (k := k) (F := E₁) l E, Algebra.adjoin F {c.f} = ⊤ →
    ∀ f : F, c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f →
    Module.finrank F E₁ = l ^ (a - 1) →
      ∃ ζ : k, IsPrimitiveRoot ζ (l ^ a) ∧ ∃ σ : E →ₐ[k] E, Function.Surjective σ ∧
        (∀ x : F, σ (algebraMap E₁ E (algebraMap F E₁ x)) = algebraMap E₁ E (algebraMap F E₁ x)) ∧
        σ c.y = algebraMap k E ζ * c.y

def TowerFormPullbackInjective : Prop :=
  ∀ (p l a : ℕ) (k F E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E]
    [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → p ≠ 2 → l.Prime → l ≠ p → p < l ^ a →
    IsFunField k F → IsFunField k E₁ → IsFunField k E →
    ∀ c : KummerCyclicCover (k := k) (F := E₁) l E, Algebra.adjoin F {c.f} = ⊤ →
    ∀ f : F, c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f →
    Module.finrank F E₁ = l ^ (a - 1) →
      ∀ η : KaehlerDifferential k F, η ≠ 0 → pull E (pull E₁ η) ≠ 0

def FormsOneDimensional : Prop :=
  ∀ (p : ℕ) (k X : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field X] [Algebra k X],
    p.Prime → IsFunField k X → ∀ θ : KaehlerDifferential k X, θ ≠ 0 →
      ∀ ω : KaehlerDifferential k X, ∃ h : X, ω = h • θ

def ComponentRegularityCriterion : Prop :=
  ∀ (p l a : ℕ) (k F E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E]
    [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → p ≠ 2 → l.Prime → l ≠ p → p < l ^ a →
    IsFunField k F → IsFunField k E₁ → IsFunField k E →
    ∀ c : KummerCyclicCover (k := k) (F := E₁) l E, Algebra.adjoin F {c.f} = ⊤ →
    ∀ f : F, c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f →
    Module.finrank F E₁ = l ^ (a - 1) → ∀ Df : HDiv k F, IsDivOf k F f Df →
    ∀ (θ : KaehlerDifferential k F) (Z : HDiv k F), FormDivIs θ Z →
    ∀ j : ℕ, j < l ^ a → ∀ g : F, g ≠ 0 →
      (c.y ^ j • pull E (pull E₁ (g • θ)) ∈ holo k E ↔
        ∀ V : HPlace k F, 0 ≤ ((l ^ a : ℕ) : ℤ) * (PadicSections.V.PlaceOrder₂ V g + Z V) + (j : ℤ) * Df V +
          (((l ^ a : ℕ) : ℤ) - 1))

def RegularFormComponentsRegular : Prop :=
  ∀ (p l a : ℕ) (k F E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E]
    [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → p ≠ 2 → l.Prime → l ≠ p → p < l ^ a →
    IsFunField k F → IsFunField k E₁ → IsFunField k E →
    ∀ c : KummerCyclicCover (k := k) (F := E₁) l E, Algebra.adjoin F {c.f} = ⊤ →
    ∀ f : F, c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f →
    Module.finrank F E₁ = l ^ (a - 1) →
    ∀ (ζ : k), IsPrimitiveRoot ζ (l ^ a) → ∀ σ : E →ₐ[k] E, Function.Surjective σ →
    (∀ x : F, σ (algebraMap E₁ E (algebraMap F E₁ x)) = algebraMap E₁ E (algebraMap F E₁ x)) →
    σ c.y = algebraMap k E ζ * c.y →
    ∀ (θ : KaehlerDifferential k F) (G : ℕ → F),
      (∑ j ∈ Finset.range (l ^ a), c.y ^ j • pull E (pull E₁ (G j • θ))) ∈ holo k E →
      ∀ j < l ^ a, c.y ^ j • pull E (pull E₁ (G j • θ)) ∈ holo k E

def FormDivisorOrderCriterion : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (θ : KaehlerDifferential k F) (Z : HDiv k F), FormDivIs θ Z → ∀ g : F, g ≠ 0 →
    ∀ G : HDiv k F, (FormIn G (g • θ) ↔ ∀ V : HPlace k F, -G V ≤ PadicSections.V.PlaceOrder₂ V g + Z V)

def ExactFormHasDivisor : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    p.Prime → IsFunField k F → ∃ t : F, dd (k := k) t ≠ 0 ∧ ∃ Z : HDiv k F, FormDivIs (dd (k := k) t) Z

end G
end PadicSections

end
