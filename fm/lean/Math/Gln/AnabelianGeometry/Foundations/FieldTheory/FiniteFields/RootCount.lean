import Mathlib

namespace PadicSections
namespace G
namespace RootCount

open Polynomial

variable {Ω : Type} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

def T (n : ℕ) : Subfield Ω where
  carrier := {z | z ^ p ^ n = z}
  mul_mem' {x y} hx hy := by simp only [Set.mem_setOf_eq] at *; rw [mul_pow, hx, hy]
  one_mem' := by simp
  add_mem' {x y} hx hy := by simp only [Set.mem_setOf_eq] at *; rw [add_pow_char_pow, hx, hy]
  zero_mem' := by simp [zero_pow (pow_ne_zero n hp.out.ne_zero)]
  neg_mem' {x} hx := by
    simp only [Set.mem_setOf_eq] at *
    have := sub_pow_char_pow (p := p) (0 : Ω) x (n := n)
    rw [zero_sub, zero_pow (pow_ne_zero n hp.out.ne_zero), zero_sub, hx] at this
    exact this
  inv_mem' x hx := by simp only [Set.mem_setOf_eq] at *; rw [inv_pow, hx]

theorem mem_T {n : ℕ} {z : Ω} : z ∈ T (Ω := Ω) p n ↔ z ^ p ^ n = z := Iff.rfl

theorem two_le (n : ℕ) (hn : 1 ≤ n) : 2 ≤ p ^ n :=
  calc 2 ≤ p := hp.out.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn

theorem T_eq_rootSet [IsAlgClosed Ω] (n : ℕ) (hn : 1 ≤ n) :
    ((T (Ω := Ω) p n : Set Ω)) = (X ^ p ^ n - X : Polynomial Ω).rootSet Ω := by
  ext z
  have hne : (X ^ p ^ n - X : Polynomial Ω) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero Ω (by have := two_le p n hn; omega)
  rw [mem_rootSet_of_ne hne]
  simp [T, sub_eq_zero]

theorem T_finite [IsAlgClosed Ω] (n : ℕ) (hn : 1 ≤ n) : ((T (Ω := Ω) p n : Set Ω)).Finite := by
  rw [T_eq_rootSet p n hn]; exact (Polynomial.rootSet_finite _ _)

theorem T_card [IsAlgClosed Ω] (n : ℕ) (hn : 1 ≤ n) : Nat.card (T (Ω := Ω) p n) = p ^ n := by
  have hsep : (X ^ p ^ n - X : Polynomial Ω).Separable :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  have hspl : ((X ^ p ^ n - X : Polynomial Ω).map (algebraMap Ω Ω)).Splits := IsAlgClosed.splits _
  have h := card_rootSet_eq_natDegree hsep hspl
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq Ω (by have := two_le p n hn; omega)] at h
  rw [← h, ← Nat.card_eq_fintype_card]
  change Nat.card ((T (Ω := Ω) p n : Set Ω)) = _
  rw [T_eq_rootSet p n hn]

end RootCount
end G
end PadicSections
