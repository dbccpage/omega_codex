import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms

namespace PadicSections
namespace G

theorem component_order_bound_iff (l j : ℕ) (hl : Odd l) (a o B : ℤ) :
    0 ≤ (l : ℤ) * (((((2 * j) / l : ℕ) : ℤ) * a + 2 * o) + 2 * B) + (((2 * j) % l : ℕ) : ℤ) * a
      + ((l : ℤ) - 1) ↔ -(B + rhZ l ((j : ℤ) * a)) ≤ o := by
  have hl0 : 0 < l := hl.pos
  have hdm : ((2 * j) % l : ℕ) + l * ((2 * j) / l : ℕ) = 2 * j := Nat.mod_add_div _ _
  have hdmZ : (((2 * j) % l : ℕ) : ℤ) + (l : ℤ) * (((2 * j) / l : ℕ) : ℤ) = 2 * (j : ℤ) := by
    exact_mod_cast hdm
  obtain ⟨m, hm⟩ := hl
  have key : (l : ℤ) * (((((2 * j) / l : ℕ) : ℤ) * a + 2 * o) + 2 * B) + (((2 * j) % l : ℕ) : ℤ) * a
      + ((l : ℤ) - 1) = 2 * (l : ℤ) * (o + B) + (2 * (j : ℤ) * a + l) - 1 := by
    linear_combination a * hdmZ
  rw [key]
  unfold rhZ
  have h2l : (0 : ℤ) < 2 * (l : ℤ) := by positivity
  rw [show (-(B + (2 * ((j : ℤ) * a) + (l : ℤ)) / (2 * (l : ℤ))) ≤ o) ↔
      (-(o + B) ≤ (2 * ((j : ℤ) * a) + (l : ℤ)) / (2 * (l : ℤ))) by constructor <;> intro h <;> linarith]
  rw [Int.le_ediv_iff_mul_le h2l]
  have hlZ : (l : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  generalize hX : (l : ℤ) * (o + B) = X
  have e1 : 2 * (l : ℤ) * (o + B) = 2 * X := by rw [← hX]; ring
  have e2 : -(o + B) * (2 * (l : ℤ)) = -(2 * X) := by rw [← hX]; ring
  rw [e1, e2]
  generalize hY : (j : ℤ) * a = Y
  have e3 : 2 * (j : ℤ) * a = 2 * Y := by rw [← hY]; ring
  rw [e3]
  omega

end G
end PadicSections
