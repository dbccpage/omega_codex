import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.Steps

open Polynomial

namespace GeneralLinearForms.Examples₂

theorem two_eq (α β : ℂ) : two (α + β) (α * β) = {α, β} := by
  have : (X ^ 2 - C (α + β) * X + C (α * β) : ℂ[X]) = (X - C α) * (X - C β) := by simp only [map_add, map_mul]; ring
  rw [two, this, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]; rfl

theorem exists_two (t d : ℂ) : ∃ α β, α + β = t ∧ α * β = d ∧ two t d = {α, β} := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * d) two_pos
  have a : (t + r) / 2 + (t - r) / 2 = t := by ring
  have b : (t + r) / 2 * ((t - r) / 2) = d := by linear_combination (-1 / 4 : ℂ) * hr
  exact ⟨_, _, a, b, by rw [← two_eq, a, b]⟩

theorem card_two (t d : ℂ) : (two t d).card = 2 := by obtain ⟨α, β, -, -, h⟩ := exists_two t d; simp [h]
theorem sum_two (t d : ℂ) : (two t d).sum = t := by obtain ⟨α, β, a, -, h⟩ := exists_two t d; simp [h, a]
theorem prod_two (t d : ℂ) : (two t d).prod = d := by obtain ⟨α, β, -, b, h⟩ := exists_two t d; simp [h, b]

theorem s_two : St_two := fun t d => ⟨by obtain ⟨α, β, -, -, h⟩ := exists_two t d; exact ⟨α, β, h⟩, fun α β =>
  ⟨fun h => ⟨by simpa [h] using sum_two t d, by simpa [h] using prod_two t d⟩, by rintro ⟨rfl, rfl⟩; exact two_eq α β⟩⟩

end GeneralLinearForms.Examples₂
