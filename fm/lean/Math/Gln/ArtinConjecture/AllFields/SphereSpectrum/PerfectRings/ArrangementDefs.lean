import Mathlib
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Module
variable (E V k A : Type) [Field E] [AddCommGroup V] [Module E V] [Field k] [CommRing A] [Algebra k A]

structure Arr where
  K : V → Subalgebra k A
  O : Subalgebra k A
  I : Dual E V → Subalgebra k A

namespace Arr
variable {E V k A} (𝒜 : Arr E V k A)

def R (S : Set V) : Subalgebra k A := ⨆ v ∈ S, 𝒜.K v

def ArrangementSubalgebra (S : Set V) : Subalgebra k A := 𝒜.O ⊔ 𝒜.R S

structure Valid : Prop where
  K_zero : 𝒜.K 0 = ⊥
  K_smul : ∀ (a : E) v, 𝒜.K (a • v) ≤ 𝒜.K v
  fay_identity : ∀ v w, ∀ f ∈ 𝒜.K v, ∀ g ∈ 𝒜.K w, f * g ∈ ((𝒜.K v).toSubmodule ⊔ (𝒜.K w).toSubmodule) * (𝒜.K (v + w)).toSubmodule
  flat : ∀ v, ∀ g ∈ 𝒜.K v, 1 ∈ Submodule.span k {a | a ∈ 𝒜.O ∧ a * g ∈ 𝒜.O} * (𝒜.O ⊔ 𝒜.K v).toSubmodule
  I_le : ∀ ξ, 𝒜.I ξ ≤ 𝒜.O
  const : ∀ Ξ : Set (Dual E V), Submodule.span E Ξ = ⊤ → ∀ f ∈ 𝒜.O, (∀ ξ ∈ Ξ, f ∈ 𝒜.I ξ) → f ∈ (⊥ : Subalgebra k A)
  div : ∀ v (ξ : Dual E V) (Ξ : Set (Dual E V)), ξ v = 1 → (∀ η ∈ Ξ, η v = 0) → ∀ f ∈ 𝒜.O, (∀ η ∈ Ξ, f ∈ 𝒜.I η) → ∀ g ∈ 𝒜.K v,
    f * g ∈ 𝒜.O.toSubmodule ⊔ (𝒜.I ξ ⊓ ⨅ η ∈ Ξ, 𝒜.I η).toSubmodule * (𝒜.K v).toSubmodule
  indep : ∀ v (ξ : Dual E V), ξ v = 1 → ∀ (ι : Type) [Fintype ι] (g r : ι → A), (∀ i, g i ∈ 𝒜.K v) → (∀ i, r i ∈ 𝒜.I ξ ⊔ 𝒜.R {w | ξ w = 0}) →
    (∀ c : ι → k, ∑ i, c i • g i ∈ (⊥ : Subalgebra k A) → c = 0) → ∑ i, r i * g i ∈ 𝒜.ArrangementSubalgebra {w | w ∉ E ∙ v} → r = 0

end Arr

variable {V k A} in
def cech {ι : Type} (X : Set V → Subalgebra k A) (u : ι → V) (s : List ι) : Set A := X {v | ∃ i ∈ s, u i = v}

variable {V k A} in
def lower {ι : Type} (X : Set V → Subalgebra k A) (u : ι → V) : Submodule k A := ⨆ i, (X (u '' {i}ᶜ)).toSubmodule

end ArtinAllFields.SphereSpectrum.PerfectRings
