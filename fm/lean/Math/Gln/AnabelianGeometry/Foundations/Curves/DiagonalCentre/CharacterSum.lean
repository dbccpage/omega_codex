import Mathlib

noncomputable section

open Classical

namespace PadicSections.G

namespace TorsionCharacterSum

variable {G : Type} [AddCommGroup G] {R : Type} [Field R]

theorem image_add (s : Finset G) (hs : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) {h₀ : G} (h₀s : h₀ ∈ s) :
    s.image (· + h₀) = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact hs z hz h₀ h₀s
  · rw [Finset.card_image_of_injective _ (add_left_injective h₀)]

theorem neg_mem (s : Finset G) (hs : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) (h0 : (0 : G) ∈ s) {x : G}
    (hx : x ∈ s) : -x ∈ s := by
  have := image_add s hs hx
  have h0' : (0 : G) ∈ s.image (· + x) := by rw [this]; exact h0
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h0'
  have : y = -x := eq_neg_of_add_eq_zero_left hyx
  rw [← this]; exact hy

theorem sum_shift (χ : G → R) (hχ : ∀ a b, χ (a + b) = χ a * χ b) (s : Finset G) (g : G) :
    ∑ y ∈ s.image (· + g), χ y = χ g * ∑ y ∈ s, χ y := by
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hχ, mul_comm]

theorem sum_zero (χ : G → R) (hχ : ∀ a b, χ (a + b) = χ a * χ b) (s : Finset G)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) {h₀ : G} (h₀s : h₀ ∈ s) (hne : χ h₀ ≠ 1) :
    ∑ y ∈ s, χ y = 0 := by
  have e := sum_shift χ hχ s h₀
  rw [image_add s hs h₀s] at e
  have : (1 - χ h₀) * ∑ y ∈ s, χ y = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

end TorsionCharacterSum

end PadicSections.G
