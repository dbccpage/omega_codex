import Mathlib

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace LatticeNeighbourCongruence

open Classical Finset

section

variable {G X V : Type} [Group G] [MulAction G X] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (f : X → V)

def fg (g : G) (L : X) : V := ρ g⁻¹ (f (g • L))

def TranslateFixingStabilizer (L : X) : Set G := {a | a • L = L ∧ ∀ g : G, ρ a (fg ρ f g L) = fg ρ f g L}

def Tr (nb : X → Finset X) (sc : X → X) (x : ℂ) : Prop :=
  x ≠ 0 ∧ sc.Injective ∧ ∀ L : X,
    (∀ g : G, sc (g • L) = g • sc L ∧ ∀ L' ∈ nb L, g • L' ∈ nb (g • L)) ∧ f (sc L) = f L ∧
    (∀ L' ∈ nb L, sc L ∈ nb L') ∧ ∑ L' ∈ nb L, f L' = x • f L ∧
    {v : V | ∃ a : G, a • L = L ∧ v = ρ a (f L)}.Finite ∧ 3 ≤ #(nb L) ∧
    ∀ A ∈ nb L, ∀ B ∈ nb L, ∀ C ∈ nb L, B ≠ A → C ≠ A → ∃ e ∈ TranslateFixingStabilizer ρ f L, e • A = A ∧ e • B = C

end

def InvariantAveragingProjection₂ : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  (B : Subgroup G), ∃ (U : Submodule ℂ V) (π : V →ₗ[ℂ] V),
    (∀ v, v ∈ U ↔ {w : V | ∃ b ∈ B, w = ρ b v}.Finite) ∧ ∀ v ∈ U,
      (∀ b ∈ B, ρ b (π v) = π v) ∧ ((∀ b ∈ B, ρ b v = v) → π v = v) ∧
      ∀ a ∈ Subgroup.normalizer (B : Set G), π (ρ a v) = ρ a (π v)

def A4 : Prop := ∀ (G X V : Type) [Group G] [MulAction G X] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (f : X → V) (nb : X → Finset X) (sc : X → X) (x : ℂ),
  Tr ρ f nb sc x → ∀ L : X, ∀ L' ∈ nb L, ∀ a : G, a • L = L → a • L' = L' →
    (a ∈ TranslateFixingStabilizer ρ f L ↔ a ∈ TranslateFixingStabilizer ρ f L')

def A6 : Prop := ∀ (G X V : Type) [Group G] [MulAction G X] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (f : X → V) (nb : X → Finset X) (sc : X → X) (x : ℂ),
  Tr ρ f nb sc x →
  (∀ L : X, ∃ c : ℕ → X, c 0 = L ∧ (∀ n, c (n + 1) ∈ nb (c n)) ∧
    ∀ y : V, (∀ n, ∀ a ∈ TranslateFixingStabilizer ρ f (c n), ρ a y = y) → y = 0) →
  ∀ (g g' : G) (L : X), ∀ A ∈ nb L, ∀ B ∈ nb L, fg ρ f g L = fg ρ f g' L →
    fg ρ f g A = fg ρ f g' A → fg ρ f g B = fg ρ f g' B

def AveragingFirstImplication : Prop := InvariantAveragingProjection₂ → A4
def AveragingSecondImplication : Prop := InvariantAveragingProjection₂ → A4 → A6

end LatticeNeighbourCongruence
end G
end PadicSections
