import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoCohomologyClasses

open Classical Module Submodule Finset

variable {P G : Type} [AddCommGroup G] [Module (ZMod 2) G] {V : P → Type}
  [∀ v, AddCommGroup (V v)] [∀ v, Module (ZMod 2) (V v)]

def LocalLineConditionSubmodule (r : ∀ v, G →ₗ[ZMod 2] V v) (u : ∀ v, V v) (S : Finset P) : Submodule (ZMod 2) G :=
  ⨅ (v : P) (_ : v ∉ S), (span (ZMod 2) {u v}).comap (r v)

def LocallyOrthogonalSubspace (B : ∀ v, LinearMap.BilinForm (ZMod 2) (V v)) (r : ∀ v, G →ₗ[ZMod 2] V v) (u : ∀ v, V v)
    (S : Finset P) (a : G) : Submodule (ZMod 2) G :=
  LocalLineConditionSubmodule r u S ⊓ ⨅ (v : P) (_ : v ∈ S), LinearMap.ker (B v (r v a) ∘ₗ r v)

def GlobalDualityLinearAlgebra : Prop := ∀ (P G : Type) [AddCommGroup G] [Module (ZMod 2) G] (V : P → Type)
    [∀ v, AddCommGroup (V v)] [∀ v, Module (ZMod 2) (V v)] [∀ v, Module.Finite (ZMod 2) (V v)]
    (B : ∀ v, LinearMap.BilinForm (ZMod 2) (V v)) (r : ∀ v, G →ₗ[ZMod 2] V v) (u : ∀ v, V v)
    (S₁ : Finset P),
  (∀ v, (B v).IsSymm ∧ (B v).Nondegenerate) →
  (∀ v ∉ S₁, u v ≠ 0 ∧ B v (u v) (u v) = 0 ∧ finrank (ZMod 2) (V v) = 2) →
  (∀ S ⊇ S₁, Module.Finite (ZMod 2) (LocalLineConditionSubmodule r u S) ∧
    2 * finrank (ZMod 2) (LocalLineConditionSubmodule r u S) = ∑ v ∈ S, finrank (ZMod 2) (V v)) →
  (∀ S ⊇ S₁, ∀ S' ⊇ S, ∀ φ : LocalLineConditionSubmodule r u S →ₗ[ZMod 2] ZMod 2, φ ≠ 0 →
    ∃ v ∉ S', ∀ g : LocalLineConditionSubmodule r u S, r v g = φ g • u v) →
  (∀ a : G, a ≠ 0 → ∃ S₂ : Finset P, ∀ S ⊇ S₁ ∪ S₂, a ∈ LocalLineConditionSubmodule r u S ∧
    finrank (ZMod 2) (LocalLineConditionSubmodule r u S) + 1 ≤ finrank (ZMod 2) (LocallyOrthogonalSubspace B r u S a) + #{v ∈ S | r v a ≠ 0}) →
  (∀ S ⊇ S₁, ∀ α : ∀ v, V v, (∃ g, ∀ v ∈ S, r v g = α v) ∧
    ((∀ g ∈ LocalLineConditionSubmodule r u S, ∑ v ∈ S, B v (α v) (r v g) = 0) ↔ ∃ g ∈ LocalLineConditionSubmodule r u S, ∀ v ∈ S, α v = r v g)) ∧
  ∀ a : G, a ≠ 0 → ∃ S₂ : Finset P, ∀ S ⊇ S₁ ∪ S₂,
    finrank (ZMod 2) (LocalLineConditionSubmodule r u S) + 1 = finrank (ZMod 2) (LocallyOrthogonalSubspace B r u S a) + #{v ∈ S | r v a ≠ 0}

end ModTwoCohomologyClasses
end G
end PadicSections
