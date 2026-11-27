/-!
# Constructive Exact Rationals (`Q`), Finite Sums, Vectors, and Matrices

Self-contained Core Lean 4.33.0 rational field `Q` (adapted from
`WitnessedDifference.FiniteHermitianization`) using only `[propext, Quot.sound]`
(zero `Classical.choice`, zero `Mathlib`, zero `sorry`), together with `qabs`,
`sumOver`, `sumFin`, `QVec n`, `Mat m n Q`, `dotVec`, `mulVec`, `matMul`,
`transpose`, `quadForm`, and `det4`.
-/

namespace GR002.ExactRat

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

/-! ## Integer helpers -/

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

def iabs (x : Int) : Int := if x < 0 then -x else x

/-! ## Constructive `RawRat` and quotient `Q` -/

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

abbrev Q := Quotient RawRat.setoid

namespace Q

abbrev mk (a : RawRat) : Q := Quotient.mk RawRat.setoid a
def ofInt (n : Int) : Q := mk (RawRat.ofInt n)
instance (n : Nat) : OfNat Q n := ⟨ofInt (Int.ofNat n)⟩
instance : Coe Int Q := ⟨ofInt⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.add a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_resp ha hb))
def neg : Q → Q :=
  Quotient.lift (fun a => mk (RawRat.neg a)) (fun _ _ ha => Quotient.sound (RawRat.neg_resp ha))
def sub : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.sub a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.sub_resp ha hb))
def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.mul a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_resp ha hb))
def inv : Q → Q :=
  Quotient.lift (fun a => mk (RawRat.inv a)) (fun _ _ ha => Quotient.sound (RawRat.inv_resp ha))
def div (a b : Q) : Q := mul a (inv b)
def le : Q → Q → Prop :=
  Quotient.lift₂ RawRat.le (fun _ _ _ _ ha hb => propext (RawRat.le_iff ha hb))
def lt : Q → Q → Prop :=
  Quotient.lift₂ RawRat.lt (fun _ _ _ _ ha hb => propext (RawRat.lt_iff ha hb))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Inv Q := ⟨inv⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance : DecidableEq Q :=
  fun q1 q2 => Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    if h : RawRat.equiv a b then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq))

instance (q1 q2 : Q) : Decidable (q1 ≤ q2) :=
  Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    inferInstanceAs (Decidable (RawRat.le a b))

instance (q1 q2 : Q) : Decidable (q1 < q2) :=
  Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    inferInstanceAs (Decidable (RawRat.lt a b))

theorem mk_add (a b : RawRat) : mk a + mk b = mk (RawRat.add a b) := rfl
theorem mk_sub (a b : RawRat) : mk a - mk b = mk (RawRat.sub a b) := rfl
theorem mk_mul (a b : RawRat) : mk a * mk b = mk (RawRat.mul a b) := rfl
theorem mk_neg (a : RawRat) : -mk a = mk (RawRat.neg a) := rfl
theorem mk_inv (a : RawRat) : (mk a)⁻¹ = mk (RawRat.inv a) := rfl
theorem mk_div (a b : RawRat) : mk a / mk b = mk (RawRat.mul a (RawRat.inv b)) := rfl
theorem mk_ofNat (n : Nat) : (OfNat.ofNat n : Q) = mk (RawRat.ofInt (Int.ofNat n)) := rfl
theorem mk_le (a b : RawRat) : (mk a ≤ mk b) ↔ RawRat.le a b := Iff.rfl
theorem mk_lt (a b : RawRat) : (mk a < mk b) ↔ RawRat.lt a b := Iff.rfl

macro "raw_law" : tactic =>
  `(tactic| (
    simp only [Q.mk_add, Q.mk_sub, Q.mk_mul, Q.mk_neg, Q.mk_ofNat, Q.ofInt]
    apply Quotient.sound
    change RawRat.equiv _ _
    dsimp [RawRat.equiv, RawRat.add, RawRat.sub, RawRat.mul, RawRat.neg, RawRat.ofInt]
    int_ring))

theorem add_comm (a b : Q) : a + b = b + a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem add_left_comm (a b c : Q) : a + (b + c) = b + (a + c) := by rw [← add_assoc, add_comm a b, add_assoc]
theorem add_zero (a : Q) : a + 0 = a := by induction a using Quotient.ind; raw_law
theorem zero_add (a : Q) : 0 + a = a := by induction a using Quotient.ind; raw_law
theorem add_neg_cancel (a : Q) : a + -a = 0 := by induction a using Quotient.ind; raw_law
theorem neg_add_cancel (a : Q) : -a + a = 0 := by induction a using Quotient.ind; raw_law
theorem add_neg_cancel_left (a b : Q) : a + (-a + b) = b := by rw [← add_assoc, add_neg_cancel, zero_add]
theorem neg_add_cancel_left (a b : Q) : -a + (a + b) = b := by rw [← add_assoc, neg_add_cancel, zero_add]
theorem cancel_1 (a b : Q) : a + (b + -a) = b := by rw [add_left_comm, add_neg_cancel, add_zero]
theorem cancel_1b (a b c : Q) : a + (b + (-a + c)) = b + c := by rw [add_left_comm, add_neg_cancel_left]
theorem cancel_2 (a b c : Q) : a + (b + (c + -a)) = b + c := by rw [add_left_comm, cancel_1]
theorem cancel_2b (a b c d : Q) : a + (b + (c + (-a + d))) = b + (c + d) := by rw [add_left_comm, cancel_1b]
theorem cancel_3 (a b c d : Q) : a + (b + (c + (d + -a))) = b + (c + d) := by rw [add_left_comm, cancel_2]
theorem cancel_3b (a b c d e : Q) : a + (b + (c + (d + (-a + e)))) = b + (c + (d + e)) := by rw [add_left_comm, cancel_2b]
theorem cancel_4 (a b c d e : Q) : a + (b + (c + (d + (e + -a)))) = b + (c + (d + e)) := by rw [add_left_comm, cancel_3]
theorem cancel_4b (a b c d e f : Q) : a + (b + (c + (d + (e + (-a + f))))) = b + (c + (d + (e + f))) := by rw [add_left_comm, cancel_3b]
theorem cancel_5 (a b c d e f : Q) : a + (b + (c + (d + (e + (f + -a))))) = b + (c + (d + (e + f))) := by rw [add_left_comm, cancel_4]
theorem cancel_5b (a b c d e f g : Q) : a + (b + (c + (d + (e + (f + (-a + g)))))) = b + (c + (d + (e + (f + g)))) := by rw [add_left_comm, cancel_4b]
theorem cancel_6 (a b c d e f g : Q) : a + (b + (c + (d + (e + (f + (g + -a)))))) = b + (c + (d + (e + (f + g)))) := by rw [add_left_comm, cancel_5]
theorem cancel_6b (a b c d e f g h : Q) : a + (b + (c + (d + (e + (f + (g + (-a + h))))))) = b + (c + (d + (e + (f + (g + h))))) := by rw [add_left_comm, cancel_5b]
theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_neg (a : Q) : - -a = a := by induction a using Quotient.ind; raw_law
theorem neg_zero : -(0 : Q) = 0 := rfl
theorem neg_add (a b : Q) : -(a + b) = -a + -b := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_sub (a b : Q) : -(a - b) = b - a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem mul_comm (a b : Q) : a * b = b * a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_left_comm (a b c : Q) : a * (b * c) = b * (a * c) := by rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem one_mul (a : Q) : 1 * a = a := by induction a using Quotient.ind; raw_law
theorem mul_one (a : Q) : a * 1 = a := by induction a using Quotient.ind; raw_law
theorem zero_mul (a : Q) : 0 * a = 0 := by induction a using Quotient.ind; raw_law
theorem mul_zero (a : Q) : a * 0 = 0 := by induction a using Quotient.ind; raw_law
theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_neg (a b : Q) : a * -b = -(a * b) := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_mul (a b : Q) : -a * b = -(a * b) := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem two_mul (a : Q) : 2 * a = a + a := by
  have h2 : (2 : Q) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]
theorem mul_two (a : Q) : a * 2 = a + a := by rw [mul_comm, two_mul]

theorem ofInt_zero : ofInt 0 = 0 := rfl
theorem ofInt_one : ofInt 1 = 1 := rfl
theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply Quotient.sound; change RawRat.equiv _ _; dsimp [RawRat.equiv, RawRat.ofInt, RawRat.add]; int_ring
theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  apply Quotient.sound; change RawRat.equiv _ _; dsimp [RawRat.equiv, RawRat.ofInt, RawRat.sub]; int_ring
theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply Quotient.sound; change RawRat.equiv _ _; dsimp [RawRat.equiv, RawRat.ofInt, RawRat.mul]; try int_ring
theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  apply Quotient.sound; change RawRat.equiv _ _; dsimp [RawRat.equiv, RawRat.ofInt, RawRat.neg]; try int_ring
theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  have he := Quotient.exact h
  change a * 1 = b * 1 at he
  omega

theorem mk_eq_zero_iff (a : RawRat) : mk a = 0 ↔ a.num = 0 := by
  constructor
  · intro h
    have heq := Quotient.exact h
    change a.num * 1 = 0 * a.den at heq
    have hd := a.den_pos
    omega
  · intro h
    apply Quotient.sound
    change a.num * 1 = 0 * a.den
    rw [h]
    int_ring

theorem eq_of_sub_eq_zero {a b : Q} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem sub_self (a : Q) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem div_def (a b : Q) : a / b = a * b⁻¹ := rfl

theorem mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  induction a using Quotient.ind with
  | _ a =>
    have hnum : a.num ≠ 0 := fun h0 => ha ((mk_eq_zero_iff a).mpr h0)
    apply Quotient.sound
    change (RawRat.mul a (RawRat.inv a)).num * 1 = 1 * (RawRat.mul a (RawRat.inv a)).den
    dsimp [RawRat.mul, RawRat.inv]
    rw [dif_neg hnum]
    dsimp
    int_ring

theorem inv_mul_cancel (a : Q) (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, div_mul_cancel hb]

theorem div_self {a : Q} (ha : a ≠ 0) : a / a = 1 :=
  mul_inv_cancel a ha

theorem inv_zero : (0 : Q)⁻¹ = 0 := rfl

theorem inv_mul_rev (a b : Q) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change RawRat.equiv (RawRat.inv (RawRat.mul a b)) (RawRat.mul (RawRat.inv b) (RawRat.inv a))
      dsimp [RawRat.inv, RawRat.mul]
      by_cases ha : a.num = 0
      · have hab : a.num * b.num = 0 := by rw [ha, Int.zero_mul]
        rw [dif_pos hab, dif_pos ha]
        dsimp [RawRat.equiv]
        int_ring
      · by_cases hb : b.num = 0
        · have hab : a.num * b.num = 0 := by rw [hb, Int.mul_zero]
          rw [dif_pos hab, dif_pos hb]
          dsimp [RawRat.equiv]
          int_ring
        · have hab : a.num * b.num ≠ 0 := fun h =>
            (int_mul_eq_zero h).elim ha hb
          rw [dif_neg hab, dif_neg hb, dif_neg ha]
          dsimp [RawRat.equiv]
          int_ring

theorem mul_eq_zero {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (mk (RawRat.mul a b) = 0) ↔ (mk a = 0 ∨ mk b = 0)
      rw [mk_eq_zero_iff, mk_eq_zero_iff, mk_eq_zero_iff]
      dsimp [RawRat.mul]
      constructor
      · exact int_mul_eq_zero
      · rintro (h | h)
        · rw [h, Int.zero_mul]
        · rw [h, Int.mul_zero]

theorem mul_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with
  | _ a =>
    change a.num * a.den ≤ a.num * a.den
    omega

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        change a.num * b.den ≤ b.num * a.den at hab
        change b.num * c.den ≤ c.num * b.den at hbc
        change a.num * c.den ≤ c.num * a.den
        apply int_le_of_pos_mul_le b.den_pos
        have hb0 : 0 ≤ b.den := Int.le_of_lt b.den_pos
        have ha0 : 0 ≤ a.den := Int.le_of_lt a.den_pos
        have hc0 : 0 ≤ c.den := Int.le_of_lt c.den_pos
        have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
          Int.mul_le_mul_of_nonneg_right hab hc0
        have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
          Int.mul_le_mul_of_nonneg_right hbc ha0
        have eq1 : b.den * (a.num * c.den) = (a.num * b.den) * c.den := by int_ring
        have eq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by int_ring
        have eq3 : (c.num * b.den) * a.den = b.den * (c.num * a.den) := by int_ring
        omega

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * b.den ≤ b.num * a.den at hab
      change b.num * a.den ≤ a.num * b.den at hba
      apply Quotient.sound
      change a.num * b.den = b.num * a.den
      omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den
      omega

theorem not_lt_of_le {a b : Q} (h : a ≤ b) : ¬ b < a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * b.den ≤ b.num * a.den at h
      change ¬ (b.num * a.den < a.num * b.den)
      omega

theorem le_of_not_lt {a b : Q} (h : ¬ b < a) : a ≤ b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change ¬ (b.num * a.den < a.num * b.den) at h
      change a.num * b.den ≤ b.num * a.den
      omega

theorem not_le_of_lt {a b : Q} (h : a < b) : ¬ b ≤ a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * b.den < b.num * a.den at h
      change ¬ (b.num * a.den ≤ a.num * b.den)
      omega

theorem lt_of_not_le {a b : Q} (h : ¬ b ≤ a) : a < b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change ¬ (b.num * a.den ≤ a.num * b.den) at h
      change a.num * b.den < b.num * a.den
      omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * b.den < b.num * a.den at h
      change a.num * b.den ≤ b.num * a.den
      omega

theorem lt_of_le_of_ne {a b : Q} (hab : a ≤ b) (hne : a ≠ b) : a < b := by
  if hlt : a < b then exact hlt
  else
    have hba : b ≤ a := le_of_not_lt hlt
    exact absurd (le_antisymm hab hba) hne

theorem lt_irrefl (a : Q) : ¬ a < a := by
  exact not_lt_of_le (le_refl a)

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have hle : a ≤ c := le_trans (le_of_lt hab) hbc
  apply lt_of_le_of_ne hle
  intro heq
  rw [← heq] at hbc
  exact not_le_of_lt hab hbc

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have hle : a ≤ c := le_trans hab (le_of_lt hbc)
  apply lt_of_le_of_ne hle
  intro heq
  rw [heq] at hab
  exact not_le_of_lt hbc hab

theorem lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den ≤ a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * 1
      have had := a.den_pos
      have hbd := b.den_pos
      have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg (by omega) (Int.le_of_lt hbd)
      have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (Int.le_of_lt had)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem add_pos_of_pos_of_nonneg {a b : Q} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den < a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) < (a.num * b.den + b.num * a.den) * 1
      have had := a.den_pos
      have hbd := b.den_pos
      have h1 : 0 < a.num * b.den := Int.mul_pos (by omega) hbd
      have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (Int.le_of_lt had)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem add_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  add_pos_of_pos_of_nonneg ha (le_of_lt hb)

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den ≤ a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
      have h1 : 0 ≤ a.num * b.num := Int.mul_nonneg (by omega) (by omega)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den < a.num * 1 at ha
      change 0 * b.den < b.num * 1 at hb
      change 0 * (a.den * b.den) < (a.num * b.num) * 1
      have h1 : 0 < a.num * b.num := Int.mul_pos (by omega) (by omega)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem inv_pos {a : Q} : 0 < a⁻¹ ↔ 0 < a := by
  induction a using Quotient.ind with
  | _ a =>
    change (0 * (RawRat.inv a).den < (RawRat.inv a).num * 1) ↔ (0 * a.den < a.num * 1)
    dsimp [RawRat.inv]
    by_cases ha : a.num = 0
    · rw [dif_pos ha]
      dsimp
      have h0 : 0 * a.den = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega
    · rw [dif_neg ha]
      dsimp
      have hd := a.den_pos
      have h0L : 0 * (a.num * a.num) = 0 := Int.zero_mul _
      have h0R : 0 * a.den = 0 := Int.zero_mul _
      constructor
      · intro h
        if hp : 0 < a.num then omega
        else
          have hn : a.num ≤ 0 := by omega
          have hm : a.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hn (Int.le_of_lt hd)
          omega
      · intro h
        have hp : 0 < a.num * a.den := Int.mul_pos (by omega) hd
        omega

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos.mpr hb)

theorem pos_of_nonneg_of_ne_zero {a : Q} (hge : 0 ≤ a) (hne : a ≠ 0) : 0 < a :=
  lt_of_le_of_ne hge hne.symm

theorem ne_of_gt {a b : Q} (h : b < a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact lt_irrefl b h

theorem le_iff_sub_nonneg (a b : Q) : a ≤ b ↔ 0 ≤ b - a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (a.num * b.den ≤ b.num * a.den) ↔ (0 * (b.den * a.den) ≤ (b.num * a.den - a.num * b.den) * 1)
      have h0 : 0 * (b.den * a.den) = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega

theorem lt_iff_sub_pos (a b : Q) : a < b ↔ 0 < b - a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (a.num * b.den < b.num * a.den) ↔ (0 * (b.den * a.den) < (b.num * a.den - a.num * b.den) * 1)
      have h0 : 0 * (b.den * a.den) = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [le_iff_sub_nonneg] at h ⊢
  have heq : (c + b) - (c + a) = b - a := by
    rw [sub_eq_add_neg, neg_add, add_assoc, cancel_1b, ← sub_eq_add_neg]
  rw [heq]
  exact h

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right hab c) (add_le_add_left hcd b)

theorem neg_le_neg_iff (a b : Q) : -a ≤ -b ↔ b ≤ a := by
  rw [le_iff_sub_nonneg (-a) (-b), le_iff_sub_nonneg b a]
  have heq : -b - -a = a - b := by
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  rw [heq]

theorem sub_le_sub {a b c d : Q} (hab : a ≤ b) (hdc : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add hab ((neg_le_neg_iff c d).mpr hdc)

theorem neg_nonneg_of_nonpos {a : Q} (ha : a ≤ 0) : 0 ≤ -a := by
  have h := (neg_le_neg_iff 0 a).mpr ha
  rwa [neg_zero] at h

theorem nonpos_of_neg_nonneg {a : Q} (ha : 0 ≤ -a) : a ≤ 0 := by
  have ha' : -(0 : Q) ≤ -a := by rwa [neg_zero]
  exact (neg_le_neg_iff 0 a).mp ha'

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := by
  rw [le_iff_sub_nonneg] at h ⊢
  rw [← mul_sub]
  exact mul_nonneg ha h

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem le_of_mul_le_mul_left {a b c : Q} (h : a * b ≤ a * c) (ha : 0 < a) : b ≤ c := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        change 0 * a.den < a.num * 1 at ha
        change (a.num * b.num) * (a.den * c.den) ≤ (a.num * c.num) * (a.den * b.den) at h
        change b.num * c.den ≤ c.num * b.den
        have h0 : 0 * a.den = 0 := Int.zero_mul _
        have hapos : 0 < a.num * a.den := Int.mul_pos (by omega) a.den_pos
        apply int_le_of_pos_mul_le hapos
        have hL : (a.num * a.den) * (b.num * c.den) = (a.num * b.num) * (a.den * c.den) := by int_ring
        have hR : (a.num * a.den) * (c.num * b.den) = (a.num * c.num) * (a.den * b.den) := by int_ring
        omega

theorem le_of_mul_le_mul_right {a b c : Q} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact le_of_mul_le_mul_left h hc

theorem two_mul_eq_self_imp_zero (x : Q) (h : 2 * x = x) : x = 0 := by
  have hsub : x = 0 := by
    have h1 : 2 * x - x = x - x := congrArg (· - x) h
    have h2 : 2 * x - x = x := by
      rw [two_mul, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    rw [h2, sub_self] at h1
    exact h1
  exact hsub

theorem no_int_strictly_between_zero_and_one (k : Int)
    (h0 : (0 : Q) < ofInt k) (h1 : ofInt k < 1) : False := by
  change (0 : Int) * 1 < k * 1 at h0
  change k * 1 < 1 * 1 at h1
  omega

theorem div_mul_div (a b c d : Q) : (a / b) * (c / d) = (a * c) / (b * d) := by
  simp only [div_def, inv_mul_rev, mul_assoc, mul_comm, mul_left_comm]

theorem add_div (a b c : Q) : a / c + b / c = (a + b) / c := by
  simp only [div_def, add_mul]

theorem sub_div (a b c : Q) : a / c - b / c = (a - b) / c := by
  simp only [div_def, sub_mul]

theorem neg_div (a b : Q) : (-a) / b = -(a / b) := by
  simp only [div_def, neg_mul]

theorem zero_div (a : Q) : 0 / a = 0 := by
  simp only [div_def, zero_mul]

theorem div_one (a : Q) : a / 1 = a := by
  have h1 : (1 : Q)⁻¹ = 1 := rfl
  rw [div_def, h1, mul_one]

theorem div_eq_iff {a b c : Q} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, div_mul_cancel hb]
  · intro h
    rw [h, div_def, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem eq_div_iff {a b c : Q} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h
    rw [h, div_mul_cancel hc]
  · intro h
    exact ((div_eq_iff hc).mpr h.symm).symm

end Q

macro "rat_ring" : tactic =>
  `(tactic| simp only [
    Q.sub_eq_add_neg, Q.two_mul, Q.mul_two,
    Q.mul_add, Q.add_mul, Q.mul_sub, Q.sub_mul,
    Q.mul_neg, Q.neg_mul,
    Q.neg_add, Q.neg_neg, Q.neg_zero,
    Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
    Q.add_zero, Q.zero_add,
    Q.mul_assoc, Q.mul_comm, Q.mul_left_comm,
    Q.add_assoc, Q.add_comm, Q.add_left_comm,
    Q.add_neg_cancel, Q.neg_add_cancel,
    Q.add_neg_cancel_left, Q.neg_add_cancel_left,
    Q.cancel_1, Q.cancel_1b, Q.cancel_2, Q.cancel_2b,
    Q.cancel_3, Q.cancel_3b, Q.cancel_4, Q.cancel_4b,
    Q.cancel_5, Q.cancel_5b, Q.cancel_6, Q.cancel_6b])

theorem rat_square_nonnegative (x : Q) : 0 ≤ x * x := by
  induction x using Quotient.ind with
  | _ a =>
    change 0 * (a.den * a.den) ≤ (a.num * a.num) * 1
    have h := int_sq_nonneg a.num
    have h0 : 0 * (a.den * a.den) = 0 := Int.zero_mul _
    omega

theorem rat_square_eq_zero_iff (x : Q) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases Q.mul_eq_zero.mp h with hx | hx <;> exact hx
  · intro h
    rw [h, Q.mul_zero]

/-! ## Exact absolute value `qabs` on `Q` -/

def qabs (x : Q) : Q := if x < 0 then -x else x

theorem qabs_zero : qabs 0 = 0 := by
  dsimp [qabs]
  rw [if_neg (Q.lt_irrefl 0)]

theorem qabs_of_nonneg {x : Q} (hx : 0 ≤ x) : qabs x = x := by
  dsimp [qabs]
  rw [if_neg (Q.not_lt_of_le hx)]

theorem qabs_of_nonpos {x : Q} (hx : x ≤ 0) : qabs x = -x := by
  by_cases hlt : x < 0
  · dsimp [qabs]; rw [if_pos hlt]
  · have h0 : 0 ≤ x := Q.le_of_not_lt hlt
    have heq : x = 0 := Q.le_antisymm hx h0
    rw [heq, qabs_zero, Q.neg_zero]

theorem qabs_nonneg (x : Q) : 0 ≤ qabs x := by
  dsimp [qabs]
  split
  · next hlt => exact Q.neg_nonneg_of_nonpos (Q.le_of_lt hlt)
  · next hge => exact Q.le_of_not_lt hge

theorem le_qabs_self (x : Q) : x ≤ qabs x := by
  dsimp [qabs]
  split
  · next hlt =>
    have hx : x ≤ 0 := Q.le_of_lt hlt
    exact Q.le_trans hx (Q.neg_nonneg_of_nonpos hx)
  · next _ => exact Q.le_refl x

theorem neg_le_qabs_self (x : Q) : -x ≤ qabs x := by
  dsimp [qabs]
  split
  · next _ => exact Q.le_refl (-x)
  · next hge =>
    have hx : 0 ≤ x := Q.le_of_not_lt hge
    have hnx : -x ≤ 0 := by
      have h := (Q.neg_le_neg_iff x 0).mpr hx
      rwa [Q.neg_zero] at h
    exact Q.le_trans hnx hx

theorem qabs_neg (x : Q) : qabs (-x) = qabs x := by
  by_cases h : x < 0
  · have hx : x ≤ 0 := Q.le_of_lt h
    have hnx : 0 ≤ -x := Q.neg_nonneg_of_nonpos hx
    rw [qabs_of_nonpos hx, qabs_of_nonneg hnx]
  · have hx : 0 ≤ x := Q.le_of_not_lt h
    have hnx : -x ≤ 0 := by
      have h' := (Q.neg_le_neg_iff x 0).mpr hx
      rwa [Q.neg_zero] at h'
    rw [qabs_of_nonneg hx, qabs_of_nonpos hnx, Q.neg_neg]

theorem qabs_eq_zero_iff (x : Q) : qabs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x ≤ 0 := by rw [← h]; exact le_qabs_self x
    have h2 : -x ≤ 0 := by rw [← h]; exact neg_le_qabs_self x
    have h2' : 0 ≤ x := by
      have hnn := Q.neg_nonneg_of_nonpos h2
      rwa [Q.neg_neg] at hnn
    exact Q.le_antisymm h1 h2'
  · intro h
    rw [h, qabs_zero]

theorem qabs_add_le (a b : Q) : qabs (a + b) ≤ qabs a + qabs b := by
  dsimp [qabs]
  split
  · have ha : -a ≤ qabs a := neg_le_qabs_self a
    have hb : -b ≤ qabs b := neg_le_qabs_self b
    have hsum := Q.add_le_add ha hb
    rw [← Q.neg_add] at hsum
    exact hsum
  · have ha : a ≤ qabs a := le_qabs_self a
    have hb : b ≤ qabs b := le_qabs_self b
    exact Q.add_le_add ha hb

theorem qabs_mul (a b : Q) : qabs (a * b) = qabs a * qabs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Q.mul_nonneg ha hb
    rw [qabs_of_nonneg hab, qabs_of_nonneg ha, qabs_of_nonneg hb]
  · have hb_le : b ≤ 0 := Q.le_of_lt (Q.lt_of_not_le hb)
    have hnb : 0 ≤ -b := Q.neg_nonneg_of_nonpos hb_le
    have hnab : 0 ≤ -(a * b) := by rw [← Q.mul_neg]; exact Q.mul_nonneg ha hnb
    have hab_le : a * b ≤ 0 := Q.nonpos_of_neg_nonneg hnab
    rw [qabs_of_nonpos hab_le, qabs_of_nonneg ha, qabs_of_nonpos hb_le, Q.mul_neg]
  · have ha_le : a ≤ 0 := Q.le_of_lt (Q.lt_of_not_le ha)
    have hna : 0 ≤ -a := Q.neg_nonneg_of_nonpos ha_le
    have hnab : 0 ≤ -(a * b) := by rw [← Q.neg_mul]; exact Q.mul_nonneg hna hb
    have hab_le : a * b ≤ 0 := Q.nonpos_of_neg_nonneg hnab
    rw [qabs_of_nonpos hab_le, qabs_of_nonpos ha_le, qabs_of_nonneg hb, Q.neg_mul]
  · have ha_le : a ≤ 0 := Q.le_of_lt (Q.lt_of_not_le ha)
    have hb_le : b ≤ 0 := Q.le_of_lt (Q.lt_of_not_le hb)
    have hna : 0 ≤ -a := Q.neg_nonneg_of_nonpos ha_le
    have hnb : 0 ≤ -b := Q.neg_nonneg_of_nonpos hb_le
    have hab : 0 ≤ a * b := by
      have heq : a * b = (-a) * (-b) := by rat_ring
      rw [heq]; exact Q.mul_nonneg hna hnb
    rw [qabs_of_nonneg hab, qabs_of_nonpos ha_le, qabs_of_nonpos hb_le]
    rat_ring

theorem mul_le_weight_mul_qabs (y w r : Q) (hlo : -w ≤ y) (hhi : y ≤ w) :
    y * r ≤ w * qabs r := by
  unfold qabs
  split
  · next hlt =>
    have hnr : 0 ≤ -r := Q.neg_nonneg_of_nonpos (Q.le_of_lt hlt)
    have hwy : -y ≤ w := by
      have h := (Q.neg_le_neg_iff y (-w)).mpr hlo
      rwa [Q.neg_neg] at h
    have hflip := Q.mul_le_mul_of_nonneg_right hwy hnr
    have hsign : -y * -r = y * r := by rat_ring
    rwa [hsign] at hflip
  · next hge =>
    have hnn : 0 ≤ r := Q.le_of_not_lt hge
    exact Q.mul_le_mul_of_nonneg_right hhi hnn

theorem qabs_le_iff_neg_le_and_le (a b : Q) :
    qabs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have h1 := Q.le_trans (neg_le_qabs_self a) h
      have h2 := (Q.neg_le_neg_iff b (-a)).mpr h1
      rwa [Q.neg_neg] at h2
    · exact Q.le_trans (le_qabs_self a) h
  · rintro ⟨hlo, hhi⟩
    dsimp [qabs]
    split
    · have h := (Q.neg_le_neg_iff a (-b)).mpr hlo
      rwa [Q.neg_neg] at h
    · exact hhi

/-! ## Finite sums over lists and `Fin n` -/

def sumOver {E : Type} (es : List E) (g : E → Q) : Q :=
  es.foldr (fun e acc => g e + acc) 0

@[simp] theorem sumOver_nil {E : Type} (g : E → Q) : sumOver [] g = 0 := rfl

@[simp] theorem sumOver_cons {E : Type} (e : E) (es : List E) (g : E → Q) :
    sumOver (e :: es) g = g e + sumOver es g := rfl

theorem sumOver_add {E : Type} (es : List E) (g k : E → Q) :
    sumOver es (fun e => g e + k e) = sumOver es g + sumOver es k := by
  induction es with
  | nil => simp only [sumOver_nil]; rat_ring
  | cons e es ih => simp only [sumOver_cons, ih]; rat_ring

theorem sumOver_neg {E : Type} (es : List E) (g : E → Q) :
    sumOver es (fun e => -g e) = -sumOver es g := by
  induction es with
  | nil => simp only [sumOver_nil, Q.neg_zero]
  | cons e es ih => simp only [sumOver_cons, ih, Q.neg_add]

theorem sumOver_sub {E : Type} (es : List E) (g k : E → Q) :
    sumOver es (fun e => g e - k e) = sumOver es g - sumOver es k := by
  have heq : (fun e => g e - k e) = (fun e => g e + -k e) := by
    funext e; exact Q.sub_eq_add_neg (g e) (k e)
  rw [heq, sumOver_add, sumOver_neg, ← Q.sub_eq_add_neg]

theorem sumOver_const_mul {E : Type} (es : List E) (c : Q) (g : E → Q) :
    sumOver es (fun e => c * g e) = c * sumOver es g := by
  induction es with
  | nil => simp only [sumOver_nil, Q.mul_zero]
  | cons e es ih => simp only [sumOver_cons, ih, Q.mul_add]

theorem sumOver_mul_const {E : Type} (es : List E) (g : E → Q) (c : Q) :
    sumOver es (fun e => g e * c) = sumOver es g * c := by
  induction es with
  | nil => simp only [sumOver_nil, Q.zero_mul]
  | cons e es ih => simp only [sumOver_cons, ih, Q.add_mul]

theorem sumOver_zero {E : Type} (es : List E) :
    sumOver es (fun _ => (0 : Q)) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [sumOver_cons, ih, Q.zero_add]

theorem sumOver_eq_zero_of_all_zero {E : Type} (es : List E) (g : E → Q)
    (hz : ∀ e ∈ es, g e = 0) :
    sumOver es g = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [sumOver_cons]
    rw [hz e List.mem_cons_self, ih (fun x hx => hz x (List.mem_cons_of_mem _ hx)), Q.zero_add]

theorem sumOver_le {E : Type} (es : List E) (g k : E → Q)
    (hle : ∀ e ∈ es, g e ≤ k e) :
    sumOver es g ≤ sumOver es k := by
  induction es with
  | nil => simp only [sumOver_nil]; exact Q.le_refl 0
  | cons e es ih =>
    simp only [sumOver_cons]
    have hhead := hle e List.mem_cons_self
    have htail := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    exact Q.add_le_add hhead htail

theorem sumOver_nonneg {E : Type} (es : List E) (g : E → Q)
    (hnn : ∀ e ∈ es, 0 ≤ g e) :
    0 ≤ sumOver es g := by
  rw [← sumOver_zero es]
  exact sumOver_le es (fun _ => 0) g hnn

theorem sumOver_nonneg_eq_zero_iff {E : Type} (es : List E) (g : E → Q)
    (hnn : ∀ e ∈ es, 0 ≤ g e) :
    sumOver es g = 0 ↔ ∀ e ∈ es, g e = 0 := by
  constructor
  · intro hsum e he
    induction es with
    | nil => cases he
    | cons x xs ih =>
      simp only [sumOver_cons] at hsum
      have hx : 0 ≤ g x := hnn x List.mem_cons_self
      have hxs_nn : ∀ y ∈ xs, 0 ≤ g y := fun y hy => hnn y (List.mem_cons_of_mem _ hy)
      have hxs : 0 ≤ sumOver xs g := sumOver_nonneg xs g hxs_nn
      have hx0 : g x = 0 := by
        apply Q.le_antisymm _ hx
        have := Q.add_le_add_left hxs (g x)
        rw [Q.add_zero, hsum] at this
        exact this
      have hxs0 : sumOver xs g = 0 := by
        rw [hx0, Q.zero_add] at hsum
        exact hsum
      cases he with
      | head => exact hx0
      | tail _ hmem => exact ih hxs_nn hxs0 hmem
  · exact sumOver_eq_zero_of_all_zero es g

theorem sumOver_comm {A B : Type} (xs : List A) (ys : List B) (f : A → B → Q) :
    sumOver xs (fun a => sumOver ys (fun b => f a b)) =
      sumOver ys (fun b => sumOver xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    simp only [sumOver_nil]
    symm
    exact sumOver_zero ys
  | cons x xs ih =>
    simp only [sumOver_cons, ih, sumOver_add]

def sumFin {n : Nat} (g : Fin n → Q) : Q :=
  sumOver (List.finRange n) g

theorem sumFin_add {n : Nat} (g k : Fin n → Q) :
    sumFin (fun i => g i + k i) = sumFin g + sumFin k :=
  sumOver_add (List.finRange n) g k

theorem sumFin_neg {n : Nat} (g : Fin n → Q) :
    sumFin (fun i => -g i) = -sumFin g :=
  sumOver_neg (List.finRange n) g

theorem sumFin_sub {n : Nat} (g k : Fin n → Q) :
    sumFin (fun i => g i - k i) = sumFin g - sumFin k :=
  sumOver_sub (List.finRange n) g k

theorem sumFin_const_mul {n : Nat} (c : Q) (g : Fin n → Q) :
    sumFin (fun i => c * g i) = c * sumFin g :=
  sumOver_const_mul (List.finRange n) c g

theorem sumFin_mul_const {n : Nat} (g : Fin n → Q) (c : Q) :
    sumFin (fun i => g i * c) = sumFin g * c :=
  sumOver_mul_const (List.finRange n) g c

theorem sumFin_le {n : Nat} (g k : Fin n → Q) (hle : ∀ i, g i ≤ k i) :
    sumFin g ≤ sumFin k :=
  sumOver_le (List.finRange n) g k (fun i _ => hle i)

theorem sumFin_nonneg {n : Nat} (g : Fin n → Q) (hnn : ∀ i, 0 ≤ g i) :
    0 ≤ sumFin g :=
  sumOver_nonneg (List.finRange n) g (fun i _ => hnn i)

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Q) :
    sumFin (fun i => sumFin (fun j => f i j)) =
      sumFin (fun j => sumFin (fun i => f i j)) :=
  sumOver_comm (List.finRange m) (List.finRange n) f

/-! ## Finite-dimensional vectors and matrices over `Q` -/

abbrev QVec (n : Nat) := Fin n → Q
abbrev Mat (m n : Nat) := Fin m → Fin n → Q

def vzero {n : Nat} : QVec n := fun _ => 0
def vadd {n : Nat} (u v : QVec n) : QVec n := fun i => u i + v i
def vsub {n : Nat} (u v : QVec n) : QVec n := fun i => u i - v i
def vneg {n : Nat} (u : QVec n) : QVec n := fun i => -u i
def vsmul {n : Nat} (c : Q) (u : QVec n) : QVec n := fun i => c * u i

def dotVec {n : Nat} (u v : QVec n) : Q :=
  sumFin (fun i => u i * v i)

def l1Norm {n : Nat} (v : QVec n) : Q :=
  sumFin (fun i => qabs (v i))

def linfBound {n : Nat} (v : QVec n) (B : Q) : Prop :=
  ∀ i : Fin n, qabs (v i) ≤ B

def linComb {k d : Nat} (V : Fin k → QVec d) (c : QVec k) : QVec d :=
  fun a => sumFin (fun i => c i * V i a)

def matAdd {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j + B i j
def matSub {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j - B i j
def matNeg {m n : Nat} (A : Mat m n) : Mat m n := fun i j => -A i j
def matSmul {m n : Nat} (c : Q) (A : Mat m n) : Mat m n := fun i j => c * A i j
def zeroMat (m n : Nat) : Mat m n := fun _ _ => 0
def idMat (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0
def transpose {m n : Nat} (A : Mat m n) : Mat n m := fun i j => A j i
def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => sumFin (fun t => A i t * B t j)
def mulVec {m n : Nat} (A : Mat m n) (v : QVec n) : QVec m :=
  fun i => sumFin (fun j => A i j * v j)
def quadForm {n : Nat} (v : QVec n) (A : Mat n n) : Q :=
  dotVec v (mulVec A v)

def det4 (M : Mat 4 4) : Q :=
  let det3 (a b c d e f g h i : Q) : Q :=
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
  M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
  M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
  M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
  M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

theorem dotVec_comm {n : Nat} (u v : QVec n) : dotVec u v = dotVec v u := by
  dsimp [dotVec]
  congr 1
  funext i
  exact Q.mul_comm (u i) (v i)

theorem dotVec_add_left {n : Nat} (u v w : QVec n) :
    dotVec (vadd u v) w = dotVec u w + dotVec v w := by
  dsimp [dotVec, vadd]
  rw [← sumFin_add]
  congr 1
  funext i
  exact Q.add_mul (u i) (v i) (w i)

theorem dotVec_add_right {n : Nat} (u v w : QVec n) :
    dotVec u (vadd v w) = dotVec u v + dotVec u w := by
  rw [dotVec_comm, dotVec_add_left, dotVec_comm v u, dotVec_comm w u]

theorem dotVec_sub_left {n : Nat} (u v w : QVec n) :
    dotVec (vsub u v) w = dotVec u w - dotVec v w := by
  dsimp [dotVec, vsub]
  rw [← sumFin_sub]
  congr 1
  funext i
  exact Q.sub_mul (u i) (v i) (w i)

theorem dotVec_sub_right {n : Nat} (u v w : QVec n) :
    dotVec u (vsub v w) = dotVec u v - dotVec u w := by
  rw [dotVec_comm, dotVec_sub_left, dotVec_comm v u, dotVec_comm w u]

theorem dotVec_smul_left {n : Nat} (c : Q) (u v : QVec n) :
    dotVec (vsmul c u) v = c * dotVec u v := by
  dsimp [dotVec, vsmul]
  rw [← sumFin_const_mul]
  congr 1
  funext i
  exact Q.mul_assoc c (u i) (v i)

theorem dotVec_smul_right {n : Nat} (c : Q) (u v : QVec n) :
    dotVec u (vsmul c v) = c * dotVec u v := by
  rw [dotVec_comm, dotVec_smul_left, dotVec_comm v u]

theorem dotVec_linComb_left {k d : Nat} (V : Fin k → QVec d) (c : QVec k) (w : QVec d) :
    dotVec (linComb V c) w = sumFin (fun i => c i * dotVec (V i) w) := by
  dsimp [dotVec, linComb]
  calc sumFin (fun a => sumFin (fun i => c i * V i a) * w a)
    _ = sumFin (fun a => sumFin (fun i => (c i * V i a) * w a)) := by
        congr 1; funext a; rw [← sumFin_mul_const]
    _ = sumFin (fun i => sumFin (fun a => (c i * V i a) * w a)) := sumFin_comm _
    _ = sumFin (fun i => c i * sumFin (fun a => V i a * w a)) := by
        congr 1; funext i
        rw [← sumFin_const_mul]
        congr 1; funext a; exact Q.mul_assoc _ _ _

theorem dotVec_linComb_right {k d : Nat} (w : QVec d) (V : Fin k → QVec d) (c : QVec k) :
    dotVec w (linComb V c) = sumFin (fun i => c i * dotVec w (V i)) := by
  rw [dotVec_comm, dotVec_linComb_left]
  congr 1; funext i; rw [dotVec_comm]

theorem dotVec_self_nonneg {n : Nat} (v : QVec n) : 0 ≤ dotVec v v :=
  sumFin_nonneg _ (fun i => rat_square_nonnegative (v i))

theorem dotVec_self_eq_zero_iff {n : Nat} (v : QVec n) :
    dotVec v v = 0 ↔ v = vzero := by
  constructor
  · intro h
    have hall := (sumOver_nonneg_eq_zero_iff (List.finRange n) (fun i => v i * v i)
      (fun i _ => rat_square_nonnegative (v i))).mp h
    funext i
    have hi := hall i (List.mem_finRange i)
    exact (rat_square_eq_zero_iff (v i)).mp hi
  · intro h
    rw [h]
    dsimp [dotVec, vzero]
    apply sumOver_eq_zero_of_all_zero
    intro i _
    exact Q.mul_zero 0

theorem dotVec_mulVec_transpose {m n : Nat} (y : QVec m) (J : Mat m n) (z : QVec n) :
    dotVec y (mulVec J z) = dotVec (mulVec (transpose J) y) z := by
  dsimp [dotVec, mulVec, transpose]
  calc sumFin (fun i => y i * sumFin (fun j => J i j * z j))
    _ = sumFin (fun i => sumFin (fun j => y i * (J i j * z j))) := by
        congr 1; funext i; rw [← sumFin_const_mul]
    _ = sumFin (fun j => sumFin (fun i => y i * (J i j * z j))) := sumFin_comm _
    _ = sumFin (fun j => sumFin (fun i => J i j * y i) * z j) := by
        congr 1; funext j; rw [← sumFin_mul_const]
        congr 1; funext i; rat_ring

theorem mulVec_matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) (v : QVec n) :
    mulVec (matMul A B) v = mulVec A (mulVec B v) := by
  funext i
  dsimp [mulVec, matMul]
  calc sumFin (fun j => sumFin (fun t => A i t * B t j) * v j)
    _ = sumFin (fun j => sumFin (fun t => (A i t * B t j) * v j)) := by
        congr 1; funext j; rw [← sumFin_mul_const]
    _ = sumFin (fun t => sumFin (fun j => (A i t * B t j) * v j)) := sumFin_comm _
    _ = sumFin (fun t => A i t * sumFin (fun j => B t j * v j)) := by
        congr 1; funext t; rw [← sumFin_const_mul]
        congr 1; funext j; exact Q.mul_assoc _ _ _

theorem matMul_assoc {m k l n : Nat} (A : Mat m k) (B : Mat k l) (C : Mat l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp [matMul]
  calc sumFin (fun t => sumFin (fun s => A i s * B s t) * C t j)
    _ = sumFin (fun t => sumFin (fun s => (A i s * B s t) * C t j)) := by
        congr 1; funext t; rw [← sumFin_mul_const]
    _ = sumFin (fun s => sumFin (fun t => (A i s * B s t) * C t j)) := sumFin_comm _
    _ = sumFin (fun s => A i s * sumFin (fun t => B s t * C t j)) := by
        congr 1; funext s; rw [← sumFin_const_mul]
        congr 1; funext t; exact Q.mul_assoc _ _ _

theorem transpose_matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  funext i j
  dsimp [transpose, matMul]
  congr 1; funext t; exact Q.mul_comm (A j t) (B t i)

theorem mulVec_add {m n : Nat} (A : Mat m n) (u v : QVec n) :
    mulVec A (vadd u v) = vadd (mulVec A u) (mulVec A v) := by
  funext i
  dsimp [mulVec, vadd]
  rw [← sumFin_add]
  congr 1; funext j; exact Q.mul_add (A i j) (u j) (v j)

theorem mulVec_sub {m n : Nat} (A : Mat m n) (u v : QVec n) :
    mulVec A (vsub u v) = vsub (mulVec A u) (mulVec A v) := by
  funext i
  dsimp [mulVec, vsub]
  rw [← sumFin_sub]
  congr 1; funext j; exact Q.mul_sub (A i j) (u j) (v j)

theorem mulVec_smul {m n : Nat} (A : Mat m n) (c : Q) (v : QVec n) :
    mulVec A (vsmul c v) = vsmul c (mulVec A v) := by
  funext i
  dsimp [mulVec, vsmul]
  rw [← sumFin_const_mul]
  congr 1; funext j; rat_ring

end GR002.ExactRat
