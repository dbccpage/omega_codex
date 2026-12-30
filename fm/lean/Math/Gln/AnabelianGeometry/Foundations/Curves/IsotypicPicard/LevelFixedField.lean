import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.LevelRestriction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem mem_range_inclusion_iff₂ {k L : Type} [Field k] [Field L] [Algebra k L] {E₁ E₂ : IntermediateField k L}
    (hle : E₁ ≤ E₂) (x : E₂) : x ∈ (IntermediateField.inclusion hle).range ↔ (x : L) ∈ E₁ := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy]; exact y.2
  · intro h
    exact ⟨⟨x, h⟩, Subtype.ext rfl⟩

theorem forall_levelAction_fixed_iff_mem_range_inclusion (𝒯 : T2 K k) (N : Subgroup 𝒯.Pg) (hle : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ≤ fx k 𝒯.ρ' N)
    (hfxS : (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) : Set 𝒯.T') = Fxd 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) {Q : Type} [Group Q]
    (q : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) →* Q) (hq : Function.Surjective q) (σ : Q →* (fx k 𝒯.ρ' N ≃ₐ[k] fx k 𝒯.ρ' N))
    (hσ : ∀ g z, ((σ (q g) z : fx k 𝒯.ρ' N) : 𝒯.T') = 𝒯.ρ' g z) :
    ∀ x : fx k 𝒯.ρ' N, (∀ g : Q, σ g x = x) ↔ x ∈ (IntermediateField.inclusion hle).range := by
  intro x
  constructor
  · intro h
    have hx : (x : 𝒯.T') ∈ Fxd 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) := by
      intro g hg
      have := congrArg (fun z : fx k 𝒯.ρ' N => (z : 𝒯.T')) (h (q ⟨g, hg⟩))
      simpa [hσ] using this
    rw [← hfxS] at hx
    exact (mem_range_inclusion_iff₂ hle x).mpr hx
  · intro hxr g
    have hy : (x : 𝒯.T') ∈ Fxd 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) := by
      rw [← hfxS]; exact (mem_range_inclusion_iff₂ hle x).mp hxr
    obtain ⟨g₀, rfl⟩ := hq g
    apply Subtype.ext
    rw [hσ]
    exact hy g₀ g₀.2

end A

end PadicSections.G.Mv
