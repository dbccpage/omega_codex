import Mathlib

open Classical

namespace PadicSections.G.Mv

theorem key_root_of_unity_indicator_identity {Ω : Type} [Field Ω] (l t : ℕ) (u w : Ωˣ) :
    ((if u = 1 then (l : ℤ) ^ (t + 1) else 0) - (if u ^ l = 1 then (l : ℤ) ^ t else 0)) *
      ((if u⁻¹ * w = 1 then (l : ℤ) ^ (t + 1) else 0) - (if (u⁻¹ * w) ^ l = 1 then (l : ℤ) ^ t else 0)) =
      ((l : ℤ) ^ (t + 1) * (l : ℤ) ^ (t + 1) * (if w = 1 then 1 else 0)) * (if u = 1 then 1 else 0)
      - ((l : ℤ) ^ (t + 1) * (l : ℤ) ^ t * (if w ^ l = 1 then 1 else 0)) * (if u = 1 then 1 else 0)
      - ((l : ℤ) ^ t * (l : ℤ) ^ (t + 1) * (if w ^ l = 1 then 1 else 0)) * (if u = w then 1 else 0)
      + ((l : ℤ) ^ t * (l : ℤ) ^ t * (if w ^ l = 1 then 1 else 0)) * (if u ^ l = 1 then 1 else 0) := by
  simp only [mul_pow, inv_pow, inv_mul_eq_one]
  by_cases h1 : u = 1
  · subst h1
    by_cases h2 : w = 1
    · subst h2; simp; ring
    · by_cases h3 : w ^ l = 1
      · simp [h2, h3, eq_comm (a := (1 : Ωˣ))]; ring
      · simp [h2, h3, eq_comm (a := (1 : Ωˣ))]
  · by_cases h4 : u = w
    · subst h4
      by_cases h3 : u ^ l = 1
      · simp [h1, h3]; ring
      · simp [h1, h3]
    · by_cases h3 : u ^ l = 1
      · by_cases h5 : w ^ l = 1
        · simp [h1, h3, h4, h5]
        · have : ¬ u ^ l = w ^ l := by rw [h3]; exact fun h => h5 h.symm
          simp [h1, h3, h4, h5, eq_comm (a := (1 : Ωˣ))]
      · simp [h1, h3, h4]

end PadicSections.G.Mv
