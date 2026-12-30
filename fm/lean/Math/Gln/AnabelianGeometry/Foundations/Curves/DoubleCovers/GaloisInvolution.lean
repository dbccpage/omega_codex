import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticCoverGalois

variable {C Y : Type} [Field C] [Field Y] [Algebra C Y]

theorem fd (h2 : Module.finrank C Y = 2) : FiniteDimensional C Y :=
  Module.finite_of_finrank_eq_succ h2

theorem card_two [FiniteDimensional C Y] (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y)
    (hτ : τ ≠ 1) : Fintype.card (Y ≃ₐ[C] Y) = 2 := by
  have hle : Fintype.card (Y ≃ₐ[C] Y) ≤ 2 := h2 ▸ AlgEquiv.card_le
  have hge : 1 < Fintype.card (Y ≃ₐ[C] Y) := Fintype.one_lt_card_iff.2 ⟨τ, 1, hτ⟩
  omega

theorem galois (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) : IsGalois C Y := by
  have := fd h2
  exact IsGalois.of_card_aut_eq_finrank C Y (by rw [Nat.card_eq_fintype_card, card_two h2 τ hτ, h2])

theorem eq_or (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (σ : Y ≃ₐ[C] Y) :
    σ = 1 ∨ σ = τ := by
  have := fd h2
  by_contra h
  push Not at h
  have h3 : 2 < Fintype.card (Y ≃ₐ[C] Y) := by
    rw [Fintype.two_lt_card_iff]
    exact ⟨1, τ, σ, hτ.symm, h.1.symm, fun e => h.2 e.symm⟩
  rw [card_two h2 τ hτ] at h3
  omega

theorem sq (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) : τ * τ = 1 := by
  rcases eq_or h2 τ hτ (τ * τ) with h | h
  · exact h
  · exact absurd (mul_eq_left.1 h) hτ

theorem fixed_mem (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (y : Y)
    (hy : τ y = y) : ∃ c : C, algebraMap C Y c = y := by
  have := fd h2
  have := galois h2 τ hτ
  have hfix : ∀ σ : Y ≃ₐ[C] Y, σ y = y := fun σ => by
    rcases eq_or h2 τ hτ σ with rfl | rfl
    · rfl
    · exact hy
  exact IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed y).2 hfix)

end QuadraticCoverGalois
end G
end PadicSections
