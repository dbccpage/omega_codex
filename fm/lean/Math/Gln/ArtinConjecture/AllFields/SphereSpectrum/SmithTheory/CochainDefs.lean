import Mathlib
import Gln.ArtinConjecture.AllFields.Chains.Defs
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch
variable {Γ I L : Type} [Group Γ] [MulAction Γ I] [AddCommGroup L] [DistribMulAction Γ L]

structure IsCochain (H : Subgroup Γ) (S : List I → AddSubgroup L) (c : List I → L) : Prop where
  mem : ∀ s, s ≠ [] → c s ∈ S s
  eqv : ∀ γ ∈ H, ∀ s, s ≠ [] → c (s.map (γ • ·)) = γ • c s

def EquivariantCochainsExactAt (H : Subgroup Γ) (S N : List I → AddSubgroup L) (n : ℕ) : Prop := ∀ c, IsCochain H S c → (∀ s, s.length = n + 3 → cob c s ∈ N s) →
  ∃ e, IsCochain H S e ∧ ∀ s, s.length = n + 2 → c s - cob e s ∈ N s

variable (Γ) in
structure IsFreeSheaf (S : List I → AddSubgroup L) : Prop where
  mono : ∀ ⦃t s⦄, t ≠ [] → t ⊆ s → S t ≤ S s
  smul : ∀ (γ : Γ) s, s ≠ [] → ∀ x ∈ S s, γ • x ∈ S (s.map (γ • ·))
  free : ∀ s, s ≠ [] → ∀ K : Subgroup Γ, (∀ γ ∈ K, ∀ i ∈ s, γ • i = i) → ∀ x ∈ S s, (∀ γ ∈ K, γ • x = x) → ∃ y ∈ S s, ∑ᶠ γ : K, γ.1 • y = x

end ArtinAllFields.SphereSpectrum.SmithTheory
