import Mathlib

namespace PadicSections
namespace G
namespace CyclicArcPositions

theorem add_sub_mod_add_mod_eq_add_mod (a s n x : ℕ) (hn : 0 < n) : (a + ((s + n - a % n) % n + x)) % n = (s + x) % n := by
  have h1 : a % n < n := Nat.mod_lt a hn
  show Nat.ModEq n (a + ((s + n - a % n) % n + x)) (s + x)
  calc a + ((s + n - a % n) % n + x) ≡ a % n + ((s + n - a % n) + x) [MOD n] :=
        Nat.ModEq.add (Nat.mod_modEq a n).symm (Nat.ModEq.add_right x (Nat.mod_modEq _ n))
    _ = (s + x) + n := by omega
    _ ≡ s + x [MOD n] := Nat.add_modEq_right

theorem eq_sub_mod_add_of_add_mod_eq (a y s x n : ℕ) (hn : 0 < n) (hy : y < n) (h : (a + y) % n = (s + x) % n)
    (hr : (s + n - a % n) % n + x < n) : y = (s + n - a % n) % n + x := by
  have h2 := add_sub_mod_add_mod_eq_add_mod a s n x hn
  have h3 : Nat.ModEq n (a + y) (a + ((s + n - a % n) % n + x)) :=
    (show Nat.ModEq n _ _ from h).trans (show Nat.ModEq n _ _ from h2).symm
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' a h3) hy hr

theorem eq_of_add_mod_eq_add_mod_of_lt (a x y n : ℕ) (hx : x < n) (hy : y < n) (h : (a + x) % n = (a + y) % n) : x = y :=
  Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' a h) hx hy

end CyclicArcPositions
end G
end PadicSections
