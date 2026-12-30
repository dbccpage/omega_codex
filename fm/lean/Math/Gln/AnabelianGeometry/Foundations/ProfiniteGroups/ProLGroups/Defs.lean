import Mathlib

namespace PadicSections
namespace G

def CgProL (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ k : ℕ, N.index = l ^ k

def CgChar (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) : Type :=
  {f : H →* Multiplicative (ZMod l) // IsOpen ((f.ker : Subgroup H) : Set H)}

def CgD (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) (d : ℕ) : Prop :=
  Nat.card (CgChar l H) = l ^ d

def CgFreeOn (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} (x : Fin d → G) : Prop :=
  Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G) ∧
    ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ f : Fin d → P,
      ∃ φ : G →* P, IsOpen ((φ.ker : Subgroup G) : Set G) ∧ ∀ i, φ (x i) = f i

def CgFree (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] (d : ℕ) : Prop :=
  ∃ x : Fin d → G, CgFreeOn l x

def CgFaithful (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
    N ≤ U ∧ ∀ g : G, g ∉ N → ∃ n ∈ N, g * n ≠ n * g


end G
end PadicSections
