import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.LevelRestriction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem levelAction_injective (𝒯 : T2 K k) (N : Subgroup 𝒯.Pg) (J' : Finset 𝒯.T') (hJ' : N = Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T'))
    (hfx : (fx k 𝒯.ρ' N : Set 𝒯.T') = Fxd 𝒯.ρ' N) {Q : Type} [Group Q]
    (q : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) →* Q) (hq : Function.Surjective q) (hker : ∀ g, q g = 1 ↔ (g : 𝒯.Pg) ∈ N)
    (σ : Q →* (fx k 𝒯.ρ' N ≃ₐ[k] fx k 𝒯.ρ' N))
    (hσ : ∀ g z, ((σ (q g) z : fx k 𝒯.ρ' N) : 𝒯.T') = 𝒯.ρ' g z) : Function.Injective σ := by
  rw [injective_iff_map_eq_one]
  intro x hx1
  obtain ⟨g, rfl⟩ := hq x
  apply (hker g).mpr
  have hg0 : (g : 𝒯.Pg) ∈ 𝒯.d.ker := by have := g.2; simpa [Sab] using this
  have hfixJ : ∀ x ∈ J', 𝒯.ρ' g x = x := by
    intro x hx
    have hxE : x ∈ (fx k 𝒯.ρ' N : Set 𝒯.T') := by
      rw [hfx]
      intro h hh
      rw [hJ'] at hh
      simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap,
        MulAction.mem_stabilizer_iff] at hh
      exact hh.2 x hx
    have := congrArg (fun f : fx k 𝒯.ρ' N ≃ₐ[k] fx k 𝒯.ρ' N => ((f ⟨x, hxE⟩ : fx k 𝒯.ρ' N) : 𝒯.T')) hx1
    simpa [hσ] using this
  rw [hJ']
  simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
  exact ⟨hg0, fun x hx => hfixJ x hx⟩

end A

end PadicSections.G.Mv
