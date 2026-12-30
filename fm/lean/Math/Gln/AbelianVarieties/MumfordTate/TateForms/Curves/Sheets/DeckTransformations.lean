import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG
theorem oDeck : DeckGroupFreeAction := by
  intro G A Γ iG fG iA iΓ fΓ E res rep hres h1 hmul h1res hrep hrr hall
  classical
  have huniq : ∀ γ a a', E γ a → E γ a' → res a = res a' := by
    intro γ a a' ha ha'
    have h2 := (hmul γ γ⁻¹ a a'⁻¹ ha (hmul γ γ a' a' ha' ha').2).1
    rw [mul_inv_cancel] at h2
    have h3 := h1res _ h2
    rw [map_mul, map_inv, mul_inv_eq_one] at h3
    exact h3
  have ht : ∀ σ, ∃ a, E (σ * (rep σ)⁻¹) a := fun σ => (hrep σ (rep σ)).1 (hrr σ).symm
  choose t ht using ht
  have hd : ∀ c : Γ, ∃ δ a, res a = c ∧ E δ a := by
    intro c
    obtain ⟨a, rfl⟩ := hres c
    obtain ⟨δ, hδ⟩ := hall a
    exact ⟨δ, a, rfl, hδ⟩
  choose δ ad had using hd
  have hκ : ∀ σ c, res (t σ) = c ↔ ∃ a, res a = c ∧ E (σ * (rep σ)⁻¹) a := by
    intro σ c
    constructor
    · rintro rfl
      exact ⟨t σ, rfl, ht σ⟩
    · rintro ⟨a, rfl, ha⟩
      exact huniq _ _ _ (ht σ) ha
  have hE : ∀ σ c, E (σ * (rep σ)⁻¹ * δ c * rep σ * (rep σ)⁻¹) (t σ * ad c) := by
    intro σ c
    have := (hmul _ _ _ _ (ht σ) (had c).2).1
    simpa [mul_assoc] using this
  have hrepmv : ∀ σ c, rep (σ * (rep σ)⁻¹ * δ c * rep σ) = rep σ := by
    intro σ c
    have h := (hrep _ (rep σ)).2 ⟨_, hE σ c⟩
    rw [hrr] at h
    exact h
  have hκmv : ∀ σ c, res (t (σ * (rep σ)⁻¹ * δ c * rep σ)) = res (t σ) * c := by
    intro σ c
    refine (hκ _ _).2 ⟨t σ * ad c, by rw [map_mul, (had c).1], ?_⟩
    rw [hrepmv]
    exact hE σ c
  refine ⟨fun σ => res (t σ), fun σ c => σ * (rep σ)⁻¹ * δ c * rep σ, ?_, fun σ c => hκ σ c, ?_⟩
  · apply Function.Injective.bijective_of_finite
    rintro ⟨σ, c⟩ ⟨σ', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hm, hk⟩ := h
    have hr : rep σ = rep σ' := by rw [← hrepmv σ c, hm, hrepmv]
    have hc : c = c' := by
      have h4 := congrArg (fun x => res (t x)) hm
      rw [hκmv, hκmv, hk] at h4
      exact mul_left_cancel h4
    subst hc
    rw [hr] at hm
    have h5 := mul_right_cancel (mul_right_cancel (mul_right_cancel hm))
    rw [h5]
  · intro γ a σ ha
    have hg : rep (γ * σ) = rep σ := (hrep _ _).2 ⟨a, by rwa [mul_inv_cancel_right]⟩
    refine ⟨hg, ?_, ?_⟩
    · refine (hκ _ _).2 ⟨a * t σ, by rw [map_mul], ?_⟩
      rw [hg]
      have := (hmul _ _ _ _ ha (ht σ)).1
      simpa [mul_assoc] using this
    · intro c
      simp only [hg, mul_assoc]

end MumfordTateTateForms.LU
