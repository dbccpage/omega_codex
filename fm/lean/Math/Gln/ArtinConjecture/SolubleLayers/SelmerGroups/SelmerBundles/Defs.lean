import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs

namespace ArtinSoluble

open Matrix Lines

variable {p : ℕ} [Fact p.Prime] {ι ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R] {K : Subgroup (𝔾 p)}

def Lines.coset (H : Subgroup K) (g : K) : Set (Marked p) := {q | ∃ γ ∈ H, q.φ = (γ * g : K)}

structure Lines.IsDeepCoset (S : Set (Place p)) (H : Subgroup K) (g : K) : Prop where
  ramKer_le : ∀ x : K, ↑x ∈ ramKer K S → x ∈ H
  eps_H : ∀ γ ∈ H, eps p (γ : K) = 1
  eps_g : eps p g = 1

namespace MatRep

variable (A : Type) [CommRing A] [Algebra A R] (ρ : MatRep K ν R) (S : Set (Place p))

def Detects (Q : ι → Marked p) (ℓ : ι → ν → R) : Prop :=
  ∀ h ∈ ρ.cocycles A S, (∀ i, ℓ i ⬝ᵥ h (inK K (Q i).φ) = 0) → ∃ x, ∀ g, h g = ρ g *ᵥ x - x

structure IsBundlePoint (Q : ι → Marked p) (ℓ : ι → ν → R) : Prop where
  reg : ∀ v ∈ S, localInv ρ.lin v = ⊥
  reg_tate : ∀ v ∈ S, localInv (ρ.tate A).lin v = ⊥
  detects : ρ.Detects A S Q ℓ
  detects_tate : ∃ e : ι → ν → R, (∀ i, ρ (inK K (Q i).φ) *ᵥ e i = e i) ∧ (ρ.tate A).Detects A S Q e

def SeesPairs (𝒞 : Set (Marked p)) (ℓ : ν → R) : Prop :=
  ∀ T, IsLevel K T → S ⊆ T → ∀ h ∈ ρ.cocycles A S, ∀ h' ∈ (ρ.tate A).cocycles A S,
    (¬ ∃ x, ∀ g, h g = ρ g *ᵥ x - x) → (¬ ∃ x, ∀ g, h' g = ρ.tate A g *ᵥ x - x) →
    ∃ q ∈ 𝒞, q.IsDeep K ∧ q.w ∉ T ∧ IsLineMat 1 (ρ (inK K q.φ)) ℓ 0 0 ∧ ℓ ⬝ᵥ h (inK K q.φ) ≠ 0 ∧
      ∃ e, ρ (inK K q.φ) *ᵥ e = e ∧ e ⬝ᵥ h' (inK K q.φ) ≠ 0

end MatRep

end ArtinSoluble
