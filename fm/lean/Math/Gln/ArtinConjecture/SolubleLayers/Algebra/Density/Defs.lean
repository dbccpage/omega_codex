import Mathlib
namespace ArtinSoluble.Density

variable {κ G : Type} [Field κ] [Group G]

structure SahLemmaHypotheses {V : Type} [AddCommGroup V] [Module κ V] (ρ : Representation κ G V)
    (H : Subgroup G) : Prop where
  normal : H.Normal
  trivial : ∀ γ ∈ H, ρ γ = 1
  span_eq_top : Submodule.span κ (Set.range ρ) = ⊤
  central : ∃ z : G, (∀ g, z * g * z⁻¹ * g⁻¹ ∈ H) ∧ IsUnit (ρ z - 1)

variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module κ (V i)]

def Distinct (ρ : ∀ i, Representation κ G (V i)) : Prop :=
  ∀ i j (f : V i ≃ₗ[κ] V j), (∀ g v, f (ρ i g v) = ρ j g (f v)) → i = j

def FrobeniusFree (ρ : ∀ i, Representation κ G (V i)) : Prop :=
  ringChar κ ≠ 0 → ∃ (z : G) (ζ : ι → κ), (∀ i v, ρ i z v = ζ i • v) ∧
    ∀ i j (a : ℕ), 1 ≤ a → ζ i ^ ringChar κ ^ a ≠ ζ j

theorem FrobeniusFree.of_charZero [CharZero κ] (ρ : ∀ i, Representation κ G (V i)) :
    FrobeniusFree ρ := fun h => (h ringChar.eq_zero).elim

end ArtinSoluble.Density
