import Mathlib

namespace ArtinSoluble.R
variable {A H M : Type} [CommRing A] [Group H] [AddCommGroup M] [Module A M]

structure Induced (N : Subgroup H) (ρ : Representation A H M) : Prop where
  fix : ∀ g ∈ N, ∀ x, ρ g x = x
  out : ∃ θ : M →+ M, ∀ x, ∑ᶠ q : H ⧸ N, ρ q.out (θ (ρ q.out⁻¹ x)) = x

structure InducedMod (p : ℕ) (N : Subgroup H) (ρ : Representation A H M) : Prop where
  fix : ∀ g ∈ N, ∀ x, ρ g x = x
  out : ∀ (V : Type) [AddCommGroup V] [DistribMulAction H V], (∀ v : V, p • v = 0) → (∀ g ∈ N, ∀ v : V, g • v = v) →
    ∀ f : M →+ V, (∀ g x, f (ρ g x) = g • f x) → ∃ θ : M →+ V, ∀ x, ∑ᶠ q : H ⧸ N, q.out • θ (ρ q.out⁻¹ x) = f x

end ArtinSoluble.R
