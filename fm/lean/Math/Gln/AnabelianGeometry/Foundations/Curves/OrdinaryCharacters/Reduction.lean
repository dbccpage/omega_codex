import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem levelStabilizer_antitone {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X]
    [Group G] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) {J J₁ : Set X} (h : J ⊆ J₁) :
    Sab d ρ J₁ ≤ Sab d ρ J := by
  intro g hg
  simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
  exact ⟨hg.1, fun x hx => hg.2 x (h hx)⟩

theorem levelCharacters_glue (hch : BaseLevelCharacters) (hlv : NormalLevelBelowFiniteSet) : DpE := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU hU' J'
  obtain ⟨J₀, ⟨χ, h1, h2, h3, h4⟩, χ₀, h5, h6⟩ := hch p l K k hlp hfg 𝒯 hOK Ω hU hU'
  obtain ⟨N, hLv, hle, hN⟩ := hlv p l K k hlp hfg 𝒯 hOK (J' ∪ J₀)
  refine ⟨N, hLv, le_trans hle (levelStabilizer_antitone _ _ (by simp)), hN, ⟨χ, fun i g hg => h1 i g
    (levelStabilizer_antitone _ _ (by simp) (hle hg)), h2, h3, h4⟩, χ₀, fun g hg => h5 g
    (levelStabilizer_antitone _ _ (by simp) (hle hg)), h6⟩

end PadicSections.G.Mv
