/-!
# Arithmetic of fractions with positive integer denominators

The declarations keep their original Hermitianization namespace. The spinor model
uses the same cross-product laws on its own raw fractions.
-/

namespace WitnessedDifference.FiniteHermitianization

set_option linter.unusedSimpArgs false

open Lean in
meta def intRingTactic : MacroM (TSyntax `tactic) :=
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

macro "int_ring" : tactic => intRingTactic

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hn : 0 ≤ -x := by omega
    have hp := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by int_ring
    rw [← heq]
    exact hp

theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  if hp : 0 < x then
    have h1 : 1 * 1 ≤ x * x := Int.mul_le_mul hp hp (by decide) (by omega)
    omega
  else
    have hn : 1 ≤ -x := by omega
    have h1 : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul hn hn (by decide) (by omega)
    have heq : (-x) * (-x) = x * x := by int_ring
    omega

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  if hx : x = 0 then exact hx
  else
    have hp := int_sq_pos hx
    omega

theorem int_eq_of_pos_mul_eq {c x y : Int} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  if hxy : x = y then exact hxy
  else if hgt : y < x then
    have hp : 1 * 1 ≤ c * (x - y) := Int.mul_le_mul hc (by omega) (by decide) (by omega)
    have hd : c * (x - y) = c * x - c * y := by int_ring
    omega
  else
    have hp : 1 * 1 ≤ c * (y - x) := Int.mul_le_mul hc (by omega) (by decide) (by omega)
    have hd : c * (y - x) = c * y - c * x := by int_ring
    omega

theorem int_le_of_pos_mul_le {c x y : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  if hxy : x ≤ y then exact hxy
  else
    have hgt : 1 ≤ x - y := by omega
    have hp : 1 * 1 ≤ c * (x - y) := Int.mul_le_mul hc hgt (by decide) (by omega)
    have hd : c * (x - y) = c * x - c * y := by int_ring
    omega

theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  if ha : a = 0 then exact Or.inl ha
  else if hb : b = 0 then exact Or.inr hb
  else
    have ha2 := int_sq_pos ha
    have hb2 := int_sq_pos hb
    have hp : 1 * 1 ≤ (a * a) * (b * b) := Int.mul_le_mul ha2 hb2 (by decide) (by omega)
    have hsq : (a * a) * (b * b) = (a * b) * (a * b) := by int_ring
    rw [h] at hsq
    omega

structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop := a.num * b.den = b.num * a.den

instance (a b : RawRat) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

theorem equiv_refl (a : RawRat) : equiv a a := rfl
theorem equiv_symm {a b : RawRat} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawRat} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  dsimp [equiv] at *
  apply int_eq_of_pos_mul_eq b.den_pos
  calc b.den * (a.num * c.den)
    _ = (a.num * b.den) * c.den := by int_ring
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := by int_ring
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = b.den * (c.num * a.den) := by int_ring

instance setoid : Setoid RawRat where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofInt (n : Int) : RawRat := ⟨n, 1, by decide⟩
def add (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def neg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : RawRat) : RawRat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def inv (a : RawRat) : RawRat :=
  if h : a.num = 0 then ⟨0, 1, by decide⟩
  else ⟨a.num * a.den, a.num * a.num, int_sq_pos h⟩
def le (a b : RawRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : RawRat) : Prop := a.num * b.den < b.num * a.den

instance (a b : RawRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : RawRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem add_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (add a1 b1) (add a2 b2) := by
  dsimp [equiv, add] at *
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by int_ring

theorem neg_resp {a1 a2 : RawRat} (ha : equiv a1 a2) : equiv (neg a1) (neg a2) := by
  dsimp [equiv, neg] at *; int_ring

theorem sub_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (sub a1 b1) (sub a2 b2) := by
  dsimp [equiv, sub] at *
  calc (a1.num * b1.den - b1.num * a1.den) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.den * b2.den) - (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
    _ = (a2.num * a1.den) * (b1.den * b2.den) - (b2.num * b1.den) * (a1.den * a2.den) := by rw [ha, hb]
    _ = (a2.num * b2.den - b2.num * a2.den) * (a1.den * b1.den) := by int_ring

theorem mul_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mul a1 b1) (mul a2 b2) := by
  dsimp [equiv, mul] at *
  calc (a1.num * b1.num) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.num * b2.den) := by int_ring
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by int_ring

theorem inv_resp {a b : RawRat} (h : equiv a b) : equiv (inv a) (inv b) := by
  dsimp [equiv] at h
  dsimp [inv]
  by_cases ha : a.num = 0
  · have hb : b.num = 0 := by
      have h1 : 0 * b.den = b.num * a.den := by rw [← ha, h]
      have h2 : a.den * b.num = a.den * 0 := by int_ring
      exact int_eq_of_pos_mul_eq a.den_pos h2
    rw [dif_pos ha, dif_pos hb]
    rfl
  · have hb : b.num ≠ 0 := by
      intro hb0
      have h1 : a.num * b.den = 0 * a.den := by rw [← hb0, ← h]
      have h2 : b.den * a.num = b.den * 0 := by int_ring
      exact ha (int_eq_of_pos_mul_eq b.den_pos h2)
    rw [dif_neg ha, dif_neg hb]
    dsimp [equiv]
    calc (a.num * a.den) * (b.num * b.num)
      _ = a.num * b.num * (b.num * a.den) := by int_ring
      _ = a.num * b.num * (a.num * b.den) := by rw [← h]
      _ = (b.num * b.den) * (a.num * a.num) := by int_ring

theorem le_iff {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  dsimp [equiv, le] at *
  constructor
  · intro h
    apply int_le_of_pos_mul_le (Int.mul_pos a1.den_pos b1.den_pos)
    have hpos : 0 ≤ a2.den * b2.den := Int.le_of_lt (Int.mul_pos a2.den_pos b2.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a1.den * b1.den) * (a2.num * b2.den) = (a1.num * b1.den) * (a2.den * b2.den) := by
      calc (a1.den * b1.den) * (a2.num * b2.den)
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by int_ring
        _ = (a1.num * a2.den) * (b1.den * b2.den) := by rw [← ha]
        _ = (a1.num * b1.den) * (a2.den * b2.den) := by int_ring
    have hR : (a1.den * b1.den) * (b2.num * a2.den) = (b1.num * a1.den) * (a2.den * b2.den) := by
      calc (a1.den * b1.den) * (b2.num * a2.den)
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by int_ring
        _ = (b1.num * b2.den) * (a1.den * a2.den) := by rw [← hb]
        _ = (b1.num * a1.den) * (a2.den * b2.den) := by int_ring
    omega
  · intro h
    apply int_le_of_pos_mul_le (Int.mul_pos a2.den_pos b2.den_pos)
    have hpos : 0 ≤ a1.den * b1.den := Int.le_of_lt (Int.mul_pos a1.den_pos b1.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a2.den * b2.den) * (a1.num * b1.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a2.den * b2.den) * (a1.num * b1.den)
        _ = (a1.num * a2.den) * (b1.den * b2.den) := by int_ring
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by int_ring
    have hR : (a2.den * b2.den) * (b1.num * a1.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (a2.den * b2.den) * (b1.num * a1.den)
        _ = (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by int_ring
    omega

theorem lt_iff {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    lt a1 b1 ↔ lt a2 b2 := by
  have hle1 := (le_iff hb ha).mp
  have hle2 := (le_iff hb ha).mpr
  dsimp [lt, le] at hle1 hle2 ⊢
  constructor
  · intro h
    if h2 : b2.num * a2.den ≤ a2.num * b2.den then
      have h1 := hle2 h2
      omega
    else
      omega
  · intro h
    if h1 : b1.num * a1.den ≤ a1.num * b1.den then
      have h2 := hle1 h1
      omega
    else
      omega

end RawRat

end WitnessedDifference.FiniteHermitianization
