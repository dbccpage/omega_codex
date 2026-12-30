import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a4e

theorem free_window (p : ℕ → ℝ) (hp : ∀ m, p (m + 1) < p m) (τ : Fin 3 → ℝ) :
    ∃ m : Fin 4, ∀ k, ¬ (p (m.val + 1) < τ k ∧ τ k < p m.val) := by
  by_contra h
  push Not at h
  choose f hf using h
  have hanti : StrictAnti p := strictAnti_nat_of_succ_lt hp
  have hinj : Function.Injective f := by
    intro m m' he
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
    · have h1 := hf m
      have h2 := hf m'
      rw [he] at h1
      have : p m'.val ≤ p (m.val + 1) := hanti.antitone (by omega)
      linarith [h1.1, h2.2]
    · have h1 := hf m
      have h2 := hf m'
      rw [he] at h1
      have : p m.val ≤ p (m'.val + 1) := hanti.antitone (by omega)
      linarith [h1.2, h2.1]
  have := Fintype.card_le_of_injective f hinj
  simp at this
end ArtinGaloisProofs.a4e
