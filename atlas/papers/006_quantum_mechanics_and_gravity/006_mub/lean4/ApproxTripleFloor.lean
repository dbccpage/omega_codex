import Std

/-!
Core Lean 4.33.0 (and Lean 4.36.0 compatible) exact verification of the
`COUNTER-APPROX-TRIPLE-FLOOR` rotated orthonormal triple `(R, H, K)` and witness state `v`,
refuting any uniform pure-state collision floor `L > 409 / 2400` at internal tolerance `1 / 40`.

Uses the exact rank-16 integer ring `Z12Sqrt2Sqrt5 = Z[i, omega, sqrt(2), sqrt(5)]` with
cleared rational denominators (`1, 197, 6, 150, 12, 205`) and kernel reduction
(zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

AuthorityEffect: None.
-/
namespace MUB.ApproxTripleFloor

-- ============================================================================
-- Section 1: Exact Ring Z12 = Z[i, omega] and Z12Sqrt2Sqrt5 = Z12[sqrt(2), sqrt(5)]
-- ============================================================================

/-- Exact element `a0 + a1 * i + a2 * omega + a3 * i * omega` of `Z[i, omega]`,
where `i^2 = -1` and `omega^2 = -1 - omega`. -/
structure Z12 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq, Repr

namespace Z12

def zero : Z12 := ⟨0, 0, 0, 0⟩
def one : Z12 := ⟨1, 0, 0, 0⟩
def iUnit : Z12 := ⟨0, 1, 0, 0⟩
def omega : Z12 := ⟨0, 0, 1, 0⟩
def ofInt (n : Int) : Z12 := ⟨n, 0, 0, 0⟩
def gaussian (re im : Int) : Z12 := ⟨re, im, 0, 0⟩

def isZero12 : Z12 → Bool
  | ⟨0, 0, 0, 0⟩ => true
  | _ => false

theorem isZero12_eq {x : Z12} (h : isZero12 x = true) : x = zero := by
  cases x with
  | mk a0 a1 a2 a3 =>
    unfold isZero12 at h
    split at h
    · next heq => rw [heq]; rfl
    · contradiction

def add (x y : Z12) : Z12 :=
  if isZero12 x then y
  else if isZero12 y then x
  else ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩

def sub (x y : Z12) : Z12 :=
  ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩

def neg (x : Z12) : Z12 :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩

def scale (k : Int) (x : Z12) : Z12 :=
  if isZero12 x then zero
  else ⟨k * x.a0, k * x.a1, k * x.a2, k * x.a3⟩

def mul (x y : Z12) : Z12 :=
  if isZero12 x || isZero12 y then zero
  else
    ⟨x.a0 * y.a0 - x.a1 * y.a1 - (x.a2 * y.a2 - x.a3 * y.a3),
     x.a0 * y.a1 + x.a1 * y.a0 - (x.a2 * y.a3 + x.a3 * y.a2),
     x.a0 * y.a2 - x.a1 * y.a3 + x.a2 * y.a0 - x.a3 * y.a1 - (x.a2 * y.a2 - x.a3 * y.a3),
     x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0 - (x.a2 * y.a3 + x.a3 * y.a2)⟩

def conj (x : Z12) : Z12 :=
  if isZero12 x then zero
  else ⟨x.a0 - x.a2, x.a3 - x.a1, -x.a2, x.a3⟩

def omegaPow (k : Nat) : Z12 :=
  match k % 3 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 0, 1, 0⟩
  | _ => ⟨-1, 0, -1, 0⟩

theorem iUnit_sq : mul iUnit iUnit = ofInt (-1) := rfl
theorem omega_cube : mul omega (mul omega omega) = one := rfl
theorem omega_sum : add one (add omega (mul omega omega)) = zero := rfl
theorem conj_iUnit : conj iUnit = neg iUnit := rfl
theorem conj_omega : conj omega = mul omega omega := rfl

theorem add_eq (x y : Z12) :
    add x y = ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩ := by
  unfold add
  by_cases hx : isZero12 x = true
  · simp only [hx, ↓reduceIte]
    rw [isZero12_eq hx]; cases y; simp [zero]
  · by_cases hy : isZero12 y = true
    · simp only [hx, hy, ↓reduceIte, Bool.false_eq_true]
      rw [isZero12_eq hy]; cases x; simp [zero]
    · simp only [hx, hy, ↓reduceIte, Bool.false_eq_true]

theorem scale_eq (k : Int) (x : Z12) :
    scale k x = ⟨k * x.a0, k * x.a1, k * x.a2, k * x.a3⟩ := by
  unfold scale
  by_cases hx : isZero12 x = true
  · simp only [hx, ↓reduceIte]
    rw [isZero12_eq hx]; simp [zero]
  · simp only [hx, ↓reduceIte, Bool.false_eq_true]

theorem mul_eq (x y : Z12) :
    mul x y =
      ⟨x.a0 * y.a0 - x.a1 * y.a1 - (x.a2 * y.a2 - x.a3 * y.a3),
       x.a0 * y.a1 + x.a1 * y.a0 - (x.a2 * y.a3 + x.a3 * y.a2),
       x.a0 * y.a2 - x.a1 * y.a3 + x.a2 * y.a0 - x.a3 * y.a1 - (x.a2 * y.a2 - x.a3 * y.a3),
       x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0 - (x.a2 * y.a3 + x.a3 * y.a2)⟩ := by
  unfold mul
  by_cases hxy : (isZero12 x || isZero12 y) = true
  · simp only [hxy, ↓reduceIte]
    rcases Bool.or_eq_true_iff.mp hxy with hx | hy
    · rw [isZero12_eq hx]; simp [zero]
    · rw [isZero12_eq hy]; simp [zero]
  · simp only [hxy, ↓reduceIte, Bool.false_eq_true]

theorem conj_eq (x : Z12) :
    conj x = ⟨x.a0 - x.a2, x.a3 - x.a1, -x.a2, x.a3⟩ := by
  unfold conj
  by_cases hx : isZero12 x = true
  · simp only [hx, ↓reduceIte]
    rw [isZero12_eq hx]; simp [zero]
  · simp only [hx, ↓reduceIte, Bool.false_eq_true]

theorem add_comm (x y : Z12) : add x y = add y x := by
  rw [add_eq, add_eq]
  cases x; cases y
  simp only [Z12.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem add_assoc (x y z : Z12) : add (add x y) z = add x (add y z) := by
  simp only [add_eq, Z12.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem add_zero (x : Z12) : add x zero = x := by
  cases x; simp [add_eq, zero]

theorem zero_add (x : Z12) : add zero x = x := by
  cases x; simp [add_eq, zero]

theorem mul_zero_left (y : Z12) : mul zero y = zero := by
  cases y; simp [mul, zero]

theorem mul_zero_right (x : Z12) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem scale_zero (k : Int) : scale k zero = zero := by
  simp [scale, zero]

end Z12

/-- Exact element `c0 + c1 * sqrt(2) + c2 * sqrt(5) + c3 * sqrt(10)` in `Z[i, omega, sqrt(2), sqrt(5)]`. -/
structure Z12Sqrt2Sqrt5 where
  c0 : Z12
  c1 : Z12
  c2 : Z12
  c3 : Z12
  deriving DecidableEq, Repr

namespace Z12Sqrt2Sqrt5

def zero : Z12Sqrt2Sqrt5 := ⟨Z12.zero, Z12.zero, Z12.zero, Z12.zero⟩
def one : Z12Sqrt2Sqrt5 := ⟨Z12.one, Z12.zero, Z12.zero, Z12.zero⟩
def ofZ12 (c : Z12) : Z12Sqrt2Sqrt5 := ⟨c, Z12.zero, Z12.zero, Z12.zero⟩
def ofInt (n : Int) : Z12Sqrt2Sqrt5 := ofZ12 (Z12.ofInt n)
def sqrt2Of (c : Z12) : Z12Sqrt2Sqrt5 := ⟨Z12.zero, c, Z12.zero, Z12.zero⟩
def sqrt5Of (c : Z12) : Z12Sqrt2Sqrt5 := ⟨Z12.zero, Z12.zero, c, Z12.zero⟩

def isZeroS (x : Z12Sqrt2Sqrt5) : Bool :=
  Z12.isZero12 x.c0 && Z12.isZero12 x.c1 && Z12.isZero12 x.c2 && Z12.isZero12 x.c3

def isPureZ12 (x : Z12Sqrt2Sqrt5) : Bool :=
  Z12.isZero12 x.c1 && Z12.isZero12 x.c2 && Z12.isZero12 x.c3

theorem isZeroS_eq {x : Z12Sqrt2Sqrt5} (h : isZeroS x = true) : x = zero := by
  rcases x with ⟨c0, c1, c2, c3⟩
  simp only [isZeroS, Bool.and_eq_true] at h
  rw [Z12.isZero12_eq h.1.1.1, Z12.isZero12_eq h.1.1.2, Z12.isZero12_eq h.1.2, Z12.isZero12_eq h.2]
  rfl

def add (x y : Z12Sqrt2Sqrt5) : Z12Sqrt2Sqrt5 :=
  if isZeroS x then y
  else if isZeroS y then x
  else ⟨Z12.add x.c0 y.c0, Z12.add x.c1 y.c1, Z12.add x.c2 y.c2, Z12.add x.c3 y.c3⟩

def sub (x y : Z12Sqrt2Sqrt5) : Z12Sqrt2Sqrt5 :=
  ⟨Z12.sub x.c0 y.c0, Z12.sub x.c1 y.c1, Z12.sub x.c2 y.c2, Z12.sub x.c3 y.c3⟩

def neg (x : Z12Sqrt2Sqrt5) : Z12Sqrt2Sqrt5 :=
  ⟨Z12.neg x.c0, Z12.neg x.c1, Z12.neg x.c2, Z12.neg x.c3⟩

def scale (k : Int) (x : Z12Sqrt2Sqrt5) : Z12Sqrt2Sqrt5 :=
  ⟨Z12.scale k x.c0, Z12.scale k x.c1, Z12.scale k x.c2, Z12.scale k x.c3⟩

def mul (x y : Z12Sqrt2Sqrt5) : Z12Sqrt2Sqrt5 :=
  if isZeroS x || isZeroS y then zero
  else if isPureZ12 x && isPureZ12 y then ⟨Z12.mul x.c0 y.c0, Z12.zero, Z12.zero, Z12.zero⟩
  else
    let s0 := Z12.add (Z12.mul x.c0 y.c0)
      (Z12.add (Z12.scale 2 (Z12.mul x.c1 y.c1))
        (Z12.add (Z12.scale 5 (Z12.mul x.c2 y.c2)) (Z12.scale 10 (Z12.mul x.c3 y.c3))))
    let s1 := Z12.add (Z12.mul x.c0 y.c1)
      (Z12.add (Z12.mul x.c1 y.c0)
        (Z12.scale 5 (Z12.add (Z12.mul x.c2 y.c3) (Z12.mul x.c3 y.c2))))
    let s2 := Z12.add (Z12.mul x.c0 y.c2)
      (Z12.add (Z12.mul x.c2 y.c0)
        (Z12.scale 2 (Z12.add (Z12.mul x.c1 y.c3) (Z12.mul x.c3 y.c1))))
    let s3 := Z12.add (Z12.mul x.c0 y.c3)
      (Z12.add (Z12.mul x.c3 y.c0)
        (Z12.add (Z12.mul x.c1 y.c2) (Z12.mul x.c2 y.c1)))
    ⟨s0, s1, s2, s3⟩

def conj (x : Z12Sqrt2Sqrt5) : Z12Sqrt2Sqrt5 :=
  if isZeroS x then zero
  else ⟨Z12.conj x.c0, Z12.conj x.c1, Z12.conj x.c2, Z12.conj x.c3⟩

def absSq (x : Z12Sqrt2Sqrt5) : Z12Sqrt2Sqrt5 :=
  mul (conj x) x

theorem add_eq (x y : Z12Sqrt2Sqrt5) :
    add x y = ⟨Z12.add x.c0 y.c0, Z12.add x.c1 y.c1, Z12.add x.c2 y.c2, Z12.add x.c3 y.c3⟩ := by
  unfold add
  by_cases hx : isZeroS x = true
  · simp only [hx, ↓reduceIte]
    rw [isZeroS_eq hx]; cases y; simp [zero, Z12.zero_add]
  · by_cases hy : isZeroS y = true
    · simp only [hx, hy, ↓reduceIte, Bool.false_eq_true]
      rw [isZeroS_eq hy]; cases x; simp [zero, Z12.add_zero]
    · simp only [hx, hy, ↓reduceIte, Bool.false_eq_true]

theorem conj_eq (x : Z12Sqrt2Sqrt5) :
    conj x = ⟨Z12.conj x.c0, Z12.conj x.c1, Z12.conj x.c2, Z12.conj x.c3⟩ := by
  unfold conj
  by_cases hx : isZeroS x = true
  · simp only [hx, ↓reduceIte]
    rw [isZeroS_eq hx]; simp [zero, Z12.conj_eq, Z12.zero]
  · simp only [hx, ↓reduceIte, Bool.false_eq_true]

theorem mul_eq (x y : Z12Sqrt2Sqrt5) :
    mul x y =
      ⟨Z12.add (Z12.mul x.c0 y.c0)
        (Z12.add (Z12.scale 2 (Z12.mul x.c1 y.c1))
          (Z12.add (Z12.scale 5 (Z12.mul x.c2 y.c2)) (Z12.scale 10 (Z12.mul x.c3 y.c3)))),
       Z12.add (Z12.mul x.c0 y.c1)
        (Z12.add (Z12.mul x.c1 y.c0)
          (Z12.scale 5 (Z12.add (Z12.mul x.c2 y.c3) (Z12.mul x.c3 y.c2)))),
       Z12.add (Z12.mul x.c0 y.c2)
        (Z12.add (Z12.mul x.c2 y.c0)
          (Z12.scale 2 (Z12.add (Z12.mul x.c1 y.c3) (Z12.mul x.c3 y.c1)))),
       Z12.add (Z12.mul x.c0 y.c3)
        (Z12.add (Z12.mul x.c3 y.c0)
          (Z12.add (Z12.mul x.c1 y.c2) (Z12.mul x.c2 y.c1)))⟩ := by
  unfold mul
  by_cases hxy : (isZeroS x || isZeroS y) = true
  · simp only [hxy, ↓reduceIte]
    rcases Bool.or_eq_true_iff.mp hxy with hx | hy
    · rw [isZeroS_eq hx]
      simp [zero, Z12.mul_zero_left, Z12.scale_zero, Z12.add_zero]
    · rw [isZeroS_eq hy]
      simp [zero, Z12.mul_zero_right, Z12.scale_zero, Z12.add_zero]
  · by_cases hpure : (isPureZ12 x && isPureZ12 y) = true
    · simp only [hxy, hpure, ↓reduceIte, Bool.false_eq_true]
      simp only [isPureZ12, Bool.and_eq_true] at hpure
      rcases hpure with ⟨⟨⟨hx1, hx2⟩, hx3⟩, ⟨⟨hy1, hy2⟩, hy3⟩⟩
      rw [Z12.isZero12_eq hx1, Z12.isZero12_eq hx2, Z12.isZero12_eq hx3,
        Z12.isZero12_eq hy1, Z12.isZero12_eq hy2, Z12.isZero12_eq hy3]
      simp [Z12.mul_zero_left, Z12.mul_zero_right, Z12.scale_zero, Z12.add_zero]
    · simp only [hxy, hpure, ↓reduceIte, Bool.false_eq_true]

def asPureInt (x : Z12Sqrt2Sqrt5) : Option Int :=
  if x.c0.a1 == 0 && x.c0.a2 == 0 && x.c0.a3 == 0 &&
     x.c1 == Z12.zero && x.c2 == Z12.zero && x.c3 == Z12.zero then
    some x.c0.a0
  else
    none

theorem asPureInt_some {x : Z12Sqrt2Sqrt5} {n : Int} (h : x.asPureInt = some n) :
    x = ofInt n := by
  cases x with
  | mk c0 c1 c2 c3 =>
    cases c0 with
    | mk a0 a1 a2 a3 =>
      simp only [asPureInt, Bool.and_eq_true, beq_iff_eq] at h
      split at h
      · next cond =>
        rcases cond with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hc1⟩, hc2⟩, hc3⟩
        have hn : a0 = n := Option.some.inj h
        subst hn; subst h1; subst h2; subst h3; subst hc1; subst hc2; subst hc3
        rfl
      · cases h

end Z12Sqrt2Sqrt5

-- ============================================================================
-- Section 2: Cleared-Denominator Bases I, R, H, K and Witness State v
-- ============================================================================

structure Ray where
  num : Fin 6 → Z12Sqrt2Sqrt5
  normSq : Int

def sum6 (f : Fin 6 → Z12Sqrt2Sqrt5) : Z12Sqrt2Sqrt5 :=
  Z12Sqrt2Sqrt5.add
    (Z12Sqrt2Sqrt5.add (Z12Sqrt2Sqrt5.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
      (f ⟨2, by decide⟩))
    (Z12Sqrt2Sqrt5.add (Z12Sqrt2Sqrt5.add (f ⟨3, by decide⟩) (f ⟨4, by decide⟩))
      (f ⟨5, by decide⟩))

def dot (a b : Ray) : Z12Sqrt2Sqrt5 :=
  sum6 fun i => Z12Sqrt2Sqrt5.mul (Z12Sqrt2Sqrt5.conj (a.num i)) (b.num i)

def coordBasis (j : Fin 6) : Ray :=
  { num := fun i => if i = j then Z12Sqrt2Sqrt5.one else Z12Sqrt2Sqrt5.zero
    normSq := 1 }

def rotatedBasis (j : Fin 6) : Ray :=
  if j.val == 2 then
    { num := fun i =>
        if i.val == 2 then Z12Sqrt2Sqrt5.ofInt 14
        else if i.val == 3 then Z12Sqrt2Sqrt5.ofInt 1
        else Z12Sqrt2Sqrt5.zero
      normSq := 197 }
  else if j.val == 3 then
    { num := fun i =>
        if i.val == 2 then Z12Sqrt2Sqrt5.ofInt (-1)
        else if i.val == 3 then Z12Sqrt2Sqrt5.ofInt 14
        else Z12Sqrt2Sqrt5.zero
      normSq := 197 }
  else coordBasis j

private def aEntry (k : Nat) : Z12 :=
  match k % 3 with
  | 0 => Z12.one
  | 1 => Z12.one
  | _ => Z12.neg Z12.iUnit

private def dEntry (k : Nat) : Z12 :=
  match k % 3 with
  | 0 => Z12.one
  | 1 => Z12.one
  | _ => Z12.ofInt (-1)

def hBasis (j : Fin 6) : Ray :=
  { num := fun i =>
      let forward := (j.val + 6 - i.val) % 3
      let adjoint := (i.val + 6 - j.val) % 3
      let z :=
        if i.val < 3 then
          if j.val < 3 then aEntry forward else dEntry forward
        else
          if j.val < 3 then Z12.conj (dEntry adjoint) else Z12.neg (Z12.conj (aEntry adjoint))
      Z12Sqrt2Sqrt5.ofZ12 z
    normSq := 6 }

def kBasis (j : Fin 6) : Ray :=
  if j.val % 3 == 0 then
    { num := fun i =>
        let f := Z12.omegaPow (i.val * j.val)
        if i.val < 3 then
          Z12Sqrt2Sqrt5.ofZ12 (Z12.scale 5 f)
        else
          let p := Z12.mul f (Z12.gaussian (-1) 2)
          let s := if j.val < 3 then p else Z12.neg p
          Z12Sqrt2Sqrt5.sqrt5Of s
      normSq := 150 }
  else
    { num := fun i =>
        let f := Z12.omegaPow (i.val * j.val)
        if i.val < 3 then
          Z12Sqrt2Sqrt5.sqrt2Of f
        else
          let w := if j.val % 3 == 1 then Z12.omegaPow 2 else Z12.omega
          let p := Z12.mul f (Z12.mul (Z12.gaussian 1 1) w)
          let s := if j.val < 3 then p else Z12.neg p
          Z12Sqrt2Sqrt5.ofZ12 s
      normSq := 12 }

def witnessV : Ray :=
  { num := fun i =>
      match i.val with
      | 0 => Z12Sqrt2Sqrt5.ofZ12 (Z12.gaussian (-1) 6)
      | 1 => Z12Sqrt2Sqrt5.ofZ12 (Z12.gaussian (-5) 2)
      | 2 => Z12Sqrt2Sqrt5.ofZ12 (Z12.gaussian 5 4)
      | 3 => Z12Sqrt2Sqrt5.ofZ12 (Z12.gaussian (-2) (-4))
      | 4 => Z12Sqrt2Sqrt5.ofZ12 (Z12.gaussian 5 4)
      | _ => Z12Sqrt2Sqrt5.ofZ12 (Z12.gaussian 1 (-6))
    normSq := 205 }

-- ============================================================================
-- Section 3: Kernel-Verified Orthonormality & Internal Discrepancies
-- ============================================================================

def isOrthonormal (B : Fin 6 → Ray) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      dot (B i) (B j) == if i == j then Z12Sqrt2Sqrt5.ofInt (B i).normSq else Z12Sqrt2Sqrt5.zero

private theorem isOrthonormal_sound (B : Fin 6 → Ray) (h : isOrthonormal B = true) :
    ∀ i j : Fin 6, dot (B i) (B j) =
      if i = j then Z12Sqrt2Sqrt5.ofInt (B i).normSq else Z12Sqrt2Sqrt5.zero := by
  intro i j
  unfold isOrthonormal at h
  have hi : ((List.finRange 6).all fun j' =>
      dot (B i) (B j') == if i == j' then Z12Sqrt2Sqrt5.ofInt (B i).normSq else Z12Sqrt2Sqrt5.zero) = true :=
    List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := beq_iff_eq.mp (List.all_eq_true.mp hi j (List.mem_finRange j))
  by_cases hij : i = j
  · simp [hij] at hj ⊢; exact hj
  · simp [hij] at hj ⊢; exact hj

theorem i_orthonormal_bool : isOrthonormal coordBasis = true := rfl
theorem r_orthonormal_bool : isOrthonormal rotatedBasis = true := rfl
theorem h_orthonormal_bool : isOrthonormal hBasis = true := rfl
theorem k_orthonormal_bool : isOrthonormal kBasis = true := rfl
theorem v_normSq_exact : dot witnessV witnessV = Z12Sqrt2Sqrt5.ofInt witnessV.normSq := rfl

theorem triple_orthonormal :
    (∀ i j : Fin 6, dot (coordBasis i) (coordBasis j) =
      if i = j then Z12Sqrt2Sqrt5.ofInt (coordBasis i).normSq else Z12Sqrt2Sqrt5.zero) ∧
    (∀ i j : Fin 6, dot (rotatedBasis i) (rotatedBasis j) =
      if i = j then Z12Sqrt2Sqrt5.ofInt (rotatedBasis i).normSq else Z12Sqrt2Sqrt5.zero) ∧
    (∀ i j : Fin 6, dot (hBasis i) (hBasis j) =
      if i = j then Z12Sqrt2Sqrt5.ofInt (hBasis i).normSq else Z12Sqrt2Sqrt5.zero) ∧
    (∀ i j : Fin 6, dot (kBasis i) (kBasis j) =
      if i = j then Z12Sqrt2Sqrt5.ofInt (kBasis i).normSq else Z12Sqrt2Sqrt5.zero) ∧
    dot witnessV witnessV = Z12Sqrt2Sqrt5.ofInt witnessV.normSq :=
  ⟨isOrthonormal_sound coordBasis i_orthonormal_bool,
   isOrthonormal_sound rotatedBasis r_orthonormal_bool,
   isOrthonormal_sound hBasis h_orthonormal_bool,
   isOrthonormal_sound kBasis k_orthonormal_bool,
   v_normSq_exact⟩

def basisPairExactMUB (A B : Fin 6 → Ray) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      Z12Sqrt2Sqrt5.scale 6 (Z12Sqrt2Sqrt5.absSq (dot (A i) (B j))) ==
        Z12Sqrt2Sqrt5.ofInt ((A i).normSq * (B j).normSq)

private theorem basisPairExactMUB_sound (A B : Fin 6 → Ray) (h : basisPairExactMUB A B = true) :
    ∀ i j : Fin 6,
      Z12Sqrt2Sqrt5.scale 6 (Z12Sqrt2Sqrt5.absSq (dot (A i) (B j))) =
        Z12Sqrt2Sqrt5.ofInt ((A i).normSq * (B j).normSq) := by
  intro i j
  unfold basisPairExactMUB at h
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (List.mem_finRange j))

theorem i_h_exact_mub_bool : basisPairExactMUB coordBasis hBasis = true := rfl
theorem i_k_exact_mub_bool : basisPairExactMUB coordBasis kBasis = true := rfl
theorem h_k_exact_mub_bool : basisPairExactMUB hBasis kBasis = true := rfl

theorem i_h_exact_mub :
    ∀ i j : Fin 6,
      Z12Sqrt2Sqrt5.scale 6 (Z12Sqrt2Sqrt5.absSq (dot (coordBasis i) (hBasis j))) =
        Z12Sqrt2Sqrt5.ofInt ((coordBasis i).normSq * (hBasis j).normSq) :=
  basisPairExactMUB_sound coordBasis hBasis i_h_exact_mub_bool

theorem i_k_exact_mub :
    ∀ i j : Fin 6,
      Z12Sqrt2Sqrt5.scale 6 (Z12Sqrt2Sqrt5.absSq (dot (coordBasis i) (kBasis j))) =
        Z12Sqrt2Sqrt5.ofInt ((coordBasis i).normSq * (kBasis j).normSq) :=
  basisPairExactMUB_sound coordBasis kBasis i_k_exact_mub_bool

theorem h_k_exact_mub :
    ∀ i j : Fin 6,
      Z12Sqrt2Sqrt5.scale 6 (Z12Sqrt2Sqrt5.absSq (dot (hBasis i) (kBasis j))) =
        Z12Sqrt2Sqrt5.ofInt ((hBasis i).normSq * (kBasis j).normSq) :=
  basisPairExactMUB_sound hBasis kBasis h_k_exact_mub_bool

/-- Check `(6 * |<a, b>|^2 - den)^2` is a pure integer `m` satisfying `m * 591^2 ≤ 14^2 * 36 * den^2`. -/
def pairDiscrepancyLe14_591 (a b : Ray) : Bool :=
  let ns := Z12Sqrt2Sqrt5.absSq (dot a b)
  let den := a.normSq * b.normSq
  let diff := Z12Sqrt2Sqrt5.sub (Z12Sqrt2Sqrt5.scale 6 ns) (Z12Sqrt2Sqrt5.ofInt den)
  let sq := Z12Sqrt2Sqrt5.mul diff diff
  match sq.asPureInt with
  | some m => decide (0 ≤ m && m * 349281 ≤ 7056 * den * den)
  | none => false

def basisPairDiscrepancyLe14_591 (A B : Fin 6 → Ray) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      pairDiscrepancyLe14_591 (A i) (B j)

theorem basisPairDiscrepancyLe14_591_sound (A B : Fin 6 → Ray)
    (h : basisPairDiscrepancyLe14_591 A B = true) :
    ∀ i j : Fin 6, pairDiscrepancyLe14_591 (A i) (B j) = true := by
  intro i j
  unfold basisPairDiscrepancyLe14_591 at h
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact List.all_eq_true.mp hi j (List.mem_finRange j)

theorem pairDiscrepancyLe14_591_spec {a b : Ray}
    (h : pairDiscrepancyLe14_591 a b = true) :
    ∃ m : Int,
      let ns := Z12Sqrt2Sqrt5.absSq (dot a b)
      let den := a.normSq * b.normSq
      let diff := Z12Sqrt2Sqrt5.sub (Z12Sqrt2Sqrt5.scale 6 ns) (Z12Sqrt2Sqrt5.ofInt den)
      Z12Sqrt2Sqrt5.mul diff diff = Z12Sqrt2Sqrt5.ofInt m ∧
      0 ≤ m ∧ m * 349281 ≤ 7056 * den * den := by
  unfold pairDiscrepancyLe14_591 at h
  dsimp only at h
  split at h
  · next m heq =>
    simp only [decide_eq_true_eq, Bool.and_eq_true] at h
    exact ⟨m, Z12Sqrt2Sqrt5.asPureInt_some heq, h.1, h.2⟩
  · contradiction

theorem r_h_discrepancy_le : basisPairDiscrepancyLe14_591 rotatedBasis hBasis = true := rfl
theorem r_k_discrepancy_le : basisPairDiscrepancyLe14_591 rotatedBasis kBasis = true := rfl
theorem h_k_discrepancy_le : basisPairDiscrepancyLe14_591 hBasis kBasis = true := rfl

theorem r_h_max_attained :
    let a := rotatedBasis ⟨2, by decide⟩
    let b := hBasis ⟨0, by decide⟩
    let ns := Z12Sqrt2Sqrt5.absSq (dot a b)
    let den := a.normSq * b.normSq
    let diff := Z12Sqrt2Sqrt5.sub (Z12Sqrt2Sqrt5.scale 6 ns) (Z12Sqrt2Sqrt5.ofInt den)
    Z12Sqrt2Sqrt5.mul diff diff = Z12Sqrt2Sqrt5.ofInt 28224 ∧
    (28224 : Int) * 349281 = 7056 * den * den :=
  ⟨rfl, rfl⟩

private theorem rat_pos_of_int_pos {n : Int} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  rw [Rat.lt_iff]
  simpa using h

private theorem rat_ne_zero_of_pos {n : Int} (h : 0 < n) : (n : Rat) ≠ 0 := by
  intro heq
  have hlt := rat_pos_of_int_pos h
  rw [heq] at hlt
  exact absurd hlt (by decide)

private theorem rat_intCast_lt {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  rw [Rat.lt_iff]
  simpa using h

private theorem rat_div_eq_of_mul_eq (a b c d : Int) (hb : (b : Rat) ≠ 0) (hd : (d : Rat) ≠ 0)
    (h : a * d = c * b) : (a : Rat) / (b : Rat) = (c : Rat) / (d : Rat) := by
  rw [Rat.div_def, Rat.div_def]
  have h1 : ((a * d : Int) : Rat) = ((c * b : Int) : Rat) := congrArg Int.cast h
  have hcast : (a : Rat) * (d : Rat) = (c : Rat) * (b : Rat) := by
    simpa [Rat.intCast_mul] using h1
  calc
    (a : Rat) * (b : Rat)⁻¹
        = (a : Rat) * (b : Rat)⁻¹ * ((d : Rat) * (d : Rat)⁻¹) := by
          rw [Rat.mul_inv_cancel _ hd, Rat.mul_one]
    _ = ((a : Rat) * (d : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) := by
          rw [Rat.mul_assoc (a : Rat) (b : Rat)⁻¹ ((d : Rat) * (d : Rat)⁻¹),
            ← Rat.mul_assoc (b : Rat)⁻¹ (d : Rat) (d : Rat)⁻¹,
            Rat.mul_comm (b : Rat)⁻¹ (d : Rat),
            Rat.mul_assoc (d : Rat) (b : Rat)⁻¹ (d : Rat)⁻¹,
            ← Rat.mul_assoc (a : Rat) (d : Rat) ((b : Rat)⁻¹ * (d : Rat)⁻¹)]
    _ = ((c : Rat) * (b : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) := by rw [hcast]
    _ = (c : Rat) * ((b : Rat) * (b : Rat)⁻¹) * (d : Rat)⁻¹ := by
          rw [Rat.mul_assoc (c : Rat) (b : Rat) ((b : Rat)⁻¹ * (d : Rat)⁻¹),
            ← Rat.mul_assoc (b : Rat) (b : Rat)⁻¹ (d : Rat)⁻¹,
            ← Rat.mul_assoc (c : Rat) ((b : Rat) * (b : Rat)⁻¹) (d : Rat)⁻¹]
    _ = (c : Rat) * (d : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hb, Rat.mul_one]

private theorem rat_div_lt_of_mul_lt (a b c d : Int) (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) := by
  have hb' : (b : Rat) ≠ 0 := rat_ne_zero_of_pos hb
  have hd' : (d : Rat) ≠ 0 := rat_ne_zero_of_pos hd
  have hbd_inv : 0 < (b : Rat)⁻¹ * (d : Rat)⁻¹ :=
    Rat.mul_pos (Rat.inv_pos.mpr (rat_pos_of_int_pos hb))
      (Rat.inv_pos.mpr (rat_pos_of_int_pos hd))
  have hlt : (a : Rat) * (d : Rat) < (c : Rat) * (b : Rat) := by
    simpa [Rat.intCast_mul] using rat_intCast_lt h
  have hmul := Rat.mul_lt_mul_of_pos_right hlt hbd_inv
  have hL : ((a : Rat) * (d : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = (a : Rat) / (b : Rat) := by
    rw [Rat.div_def, Rat.mul_assoc (a : Rat) (d : Rat) ((b : Rat)⁻¹ * (d : Rat)⁻¹),
      ← Rat.mul_assoc (d : Rat) (b : Rat)⁻¹ (d : Rat)⁻¹,
      Rat.mul_comm (d : Rat) (b : Rat)⁻¹,
      Rat.mul_assoc (b : Rat)⁻¹ (d : Rat) (d : Rat)⁻¹,
      Rat.mul_inv_cancel _ hd', Rat.mul_one]
  have hR : ((c : Rat) * (b : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = (c : Rat) / (d : Rat) := by
    rw [Rat.div_def, Rat.mul_assoc (c : Rat) (b : Rat) ((b : Rat)⁻¹ * (d : Rat)⁻¹),
      ← Rat.mul_assoc (b : Rat) (b : Rat)⁻¹ (d : Rat)⁻¹,
      Rat.mul_inv_cancel _ hb', Rat.one_mul]
  rw [hL, hR] at hmul
  exact hmul

private theorem rat_add_div (a b c d : Int) (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) =
      ((a * d + c * b : Int) : Rat) / ((b * d : Int) : Rat) := by
  have hb' : (b : Rat) ≠ 0 := rat_ne_zero_of_pos hb
  have hd' : (d : Rat) ≠ 0 := rat_ne_zero_of_pos hd
  have hbd : ((b * d : Int) : Rat) ≠ 0 := rat_ne_zero_of_pos (Int.mul_pos hb hd)
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have h1 : (a : Rat) * (b : Rat)⁻¹ * ((b : Rat) * (d : Rat)) = (a : Rat) * (d : Rat) := by
    rw [← Rat.mul_assoc, Rat.mul_assoc (a : Rat) (b : Rat)⁻¹ (b : Rat),
      Rat.inv_mul_cancel _ hb', Rat.mul_one]
  have h2 : (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (d : Rat)) = (c : Rat) * (b : Rat) := by
    rw [Rat.mul_comm (b : Rat) (d : Rat), ← Rat.mul_assoc,
      Rat.mul_assoc (c : Rat) (d : Rat)⁻¹ (d : Rat), Rat.inv_mul_cancel _ hd', Rat.mul_one]
  have hsum : ((a : Rat) * (b : Rat)⁻¹ + (c : Rat) * (d : Rat)⁻¹) * ((b : Rat) * (d : Rat)) =
      ((a * d + c * b : Int) : Rat) := by
    rw [Rat.add_mul, h1, h2, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul]
  calc
    (a : Rat) * (b : Rat)⁻¹ + (c : Rat) * (d : Rat)⁻¹
        = ((a : Rat) * (b : Rat)⁻¹ + (c : Rat) * (d : Rat)⁻¹) *
            (((b : Rat) * (d : Rat)) * ((b : Rat) * (d : Rat))⁻¹) := by
          rw [Rat.mul_inv_cancel _ (by rw [← Rat.intCast_mul]; exact hbd), Rat.mul_one]
    _ = (((a : Rat) * (b : Rat)⁻¹ + (c : Rat) * (d : Rat)⁻¹) * ((b : Rat) * (d : Rat))) *
          ((b : Rat) * (d : Rat))⁻¹ := by
          rw [← Rat.mul_assoc ((a : Rat) * (b : Rat)⁻¹ + (c : Rat) * (d : Rat)⁻¹)]
    _ = ((a * d + c * b : Int) : Rat) * ((b * d : Int) : Rat)⁻¹ := by
          rw [hsum, Rat.intCast_mul]

theorem r_h_k_max_discrepancy_lt_one_fortieth :
    (14 : Rat) / 591 < 1 / 40 := by
  have h := rat_div_lt_of_mul_lt 14 591 1 40 (by decide) (by decide) (by decide)
  simpa using h

-- ============================================================================
-- Section 4: Collision Sums, Mean Cost Below 409/2400 & R_1 Witness
-- ============================================================================

/-- Total probability `∑ j, p(B_j, v)` with cleared common denominator `lcmDen`. -/
def clearedProbSum (B : Fin 6 → Ray) (lcmDen : Int) : Z12Sqrt2Sqrt5 :=
  sum6 fun j =>
    let d := (B j).normSq * witnessV.normSq
    let scale := lcmDen / d
    Z12Sqrt2Sqrt5.scale scale (Z12Sqrt2Sqrt5.absSq (dot (B j) witnessV))

/-- Collision sum `∑ j, p(B_j, v)^2` with cleared common denominator `lcmDen^2`. -/
def clearedCollisionSum (B : Fin 6 → Ray) (lcmDen : Int) : Z12Sqrt2Sqrt5 :=
  sum6 fun j =>
    let d := (B j).normSq * witnessV.normSq
    let scale := lcmDen / d
    let ns := Z12Sqrt2Sqrt5.absSq (dot (B j) witnessV)
    Z12Sqrt2Sqrt5.scale (scale * scale) (Z12Sqrt2Sqrt5.mul ns ns)

theorem v_prob_sums_one :
    clearedProbSum rotatedBasis 40385 = Z12Sqrt2Sqrt5.ofInt 40385 ∧
    clearedProbSum hBasis 1230 = Z12Sqrt2Sqrt5.ofInt 1230 ∧
    clearedProbSum kBasis 61500 = Z12Sqrt2Sqrt5.ofInt 61500 :=
  ⟨rfl, rfl, rfl⟩

theorem v_collision_sums_exact :
    clearedCollisionSum rotatedBasis 40385 = Z12Sqrt2Sqrt5.ofInt 279821645 ∧
    (279821645 : Rat) / (40385 * 40385) = 55964329 / 326189645 ∧
    clearedCollisionSum hBasis 1230 = Z12Sqrt2Sqrt5.ofInt 259126 ∧
    (259126 : Rat) / (1230 * 1230) = 129563 / 756450 ∧
    clearedCollisionSum kBasis 61500 = Z12Sqrt2Sqrt5.ofInt 633471000 ∧
    (633471000 : Rat) / (61500 * 61500) = 211157 / 1260750 := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · have h := rat_div_eq_of_mul_eq 279821645 (40385 * 40385) 55964329 326189645
      (rat_ne_zero_of_pos (by decide)) (rat_ne_zero_of_pos (by decide)) rfl
    have h40385 : ((40385 * 40385 : Int) : Rat) = (40385 : Rat) * (40385 : Rat) := by
      rw [Rat.intCast_mul]; rfl
    rw [← h40385]
    exact h
  · have h := rat_div_eq_of_mul_eq 259126 (1230 * 1230) 129563 756450
      (rat_ne_zero_of_pos (by decide)) (rat_ne_zero_of_pos (by decide)) rfl
    have h1230 : ((1230 * 1230 : Int) : Rat) = (1230 : Rat) * (1230 : Rat) := by
      rw [Rat.intCast_mul]; rfl
    rw [← h1230]
    exact h
  · have h := rat_div_eq_of_mul_eq 633471000 (61500 * 61500) 211157 1260750
      (rat_ne_zero_of_pos (by decide)) (rat_ne_zero_of_pos (by decide)) rfl
    have h61500 : ((61500 * 61500 : Int) : Rat) = (61500 : Rat) * (61500 : Rat) := by
      rw [Rat.intCast_mul]; rfl
    rw [← h61500]
    exact h

theorem v_cost_below_409_2400 :
    let cR : Rat := 55964329 / 326189645
    let cH : Rat := 129563 / 756450
    let cK : Rat := 211157 / 1260750
    let mean : Rat := (cR + cH + cK) / 3
    mean = 37454688212 / 220178010375 ∧
    (409 : Rat) / 2400 - mean = 2154060461 / 7045696332000 ∧
    mean < (409 : Rat) / 2400 := by
  dsimp only
  have h1 : ((55964329 : Int) : Rat) / ((326189645 : Int) : Rat) +
        ((129563 : Int) : Rat) / ((756450 : Int) : Rat) =
      ((55964329 * 756450 + 129563 * 326189645 : Int) : Rat) /
        ((326189645 * 756450 : Int) : Rat) :=
    rat_add_div 55964329 326189645 129563 756450 (by decide) (by decide)
  have h2 : ((55964329 * 756450 + 129563 * 326189645 : Int) : Rat) /
        ((326189645 * 756450 : Int) : Rat) +
        ((211157 : Int) : Rat) / ((1260750 : Int) : Rat) =
      (((55964329 * 756450 + 129563 * 326189645) * 1260750 +
          211157 * (326189645 * 756450) : Int) : Rat) /
        ((326189645 * 756450 * 1260750 : Int) : Rat) :=
    rat_add_div _ _ 211157 1260750 (by decide) (by decide)
  have hsum : ((55964329 : Int) : Rat) / ((326189645 : Int) : Rat) +
        ((129563 : Int) : Rat) / ((756450 : Int) : Rat) +
        ((211157 : Int) : Rat) / ((1260750 : Int) : Rat) =
      ((3 * 37454688212 : Int) : Rat) / ((220178010375 : Int) : Rat) := by
    rw [h1, h2]
    exact rat_div_eq_of_mul_eq _ _ (3 * 37454688212) 220178010375
      (rat_ne_zero_of_pos (by decide)) (rat_ne_zero_of_pos (by decide)) rfl
  have hmean : (55964329 / 326189645 + 129563 / 756450 + 211157 / 1260750 : Rat) / 3 =
      37454688212 / 220178010375 := by
    have hsum' : (55964329 / 326189645 + 129563 / 756450 + 211157 / 1260750 : Rat) =
        ((3 * 37454688212 : Int) : Rat) / ((220178010375 : Int) : Rat) := hsum
    rw [hsum', Rat.div_def, Rat.div_def]
    have hnum : ((3 * 37454688212 : Int) : Rat) =
        ((3 : Int) : Rat) * ((37454688212 : Int) : Rat) :=
      Rat.intCast_mul 3 37454688212
    have h3 : (3 : Rat) = ((3 : Int) : Rat) := rfl
    have hnum_r : (37454688212 : Rat) = ((37454688212 : Int) : Rat) := rfl
    have hden_r : (220178010375 : Rat) = ((220178010375 : Int) : Rat) := rfl
    rw [hnum, h3, hnum_r, hden_r]
    rw [Rat.mul_comm ((3 : Int) : Rat) ((37454688212 : Int) : Rat),
      Rat.mul_assoc ((37454688212 : Int) : Rat) ((3 : Int) : Rat) ((220178010375 : Int) : Rat)⁻¹,
      Rat.mul_comm ((3 : Int) : Rat) ((220178010375 : Int) : Rat)⁻¹,
      ← Rat.mul_assoc ((37454688212 : Int) : Rat) ((220178010375 : Int) : Rat)⁻¹ ((3 : Int) : Rat),
      Rat.mul_assoc (((37454688212 : Int) : Rat) * ((220178010375 : Int) : Rat)⁻¹)
        ((3 : Int) : Rat) ((3 : Int) : Rat)⁻¹,
      Rat.mul_inv_cancel _ (rat_ne_zero_of_pos (by decide)), Rat.mul_one, ← Rat.div_def]
  refine ⟨hmean, ?_, ?_⟩
  · rw [hmean, Rat.sub_eq_add_neg]
    have hneg : -((37454688212 : Rat) / 220178010375) =
        ((-37454688212 : Int) : Rat) / ((220178010375 : Int) : Rat) := by
      rw [Rat.div_def, ← Rat.neg_mul]; rfl
    have h409 : (409 : Rat) / 2400 = ((409 : Int) : Rat) / ((2400 : Int) : Rat) := rfl
    have hdiff : (2154060461 : Rat) / 7045696332000 =
        ((2154060461 : Int) : Rat) / ((7045696332000 : Int) : Rat) := rfl
    rw [hneg, h409, hdiff, rat_add_div 409 2400 (-37454688212) 220178010375 (by decide) (by decide)]
    exact rat_div_eq_of_mul_eq _ _ 2154060461 7045696332000
      (rat_ne_zero_of_pos (by decide)) (rat_ne_zero_of_pos (by decide)) rfl
  · rw [hmean]
    exact rat_div_lt_of_mul_lt 37454688212 220178010375 409 2400
      (by decide) (by decide) (by decide)

theorem r1_v_discrepancy_gt_one_fortieth :
    Z12Sqrt2Sqrt5.absSq (dot (rotatedBasis ⟨1, by decide⟩) witnessV) =
      Z12Sqrt2Sqrt5.ofInt 29 ∧
    (rotatedBasis ⟨1, by decide⟩).normSq * witnessV.normSq = 205 ∧
    (1 : Rat) / 6 - 29 / 205 = 31 / 1230 ∧
    (1 : Rat) / 40 < 31 / 1230 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Rat.sub_eq_add_neg]
    have hneg : -((29 : Rat) / 205) = ((-29 : Int) : Rat) / ((205 : Int) : Rat) := by
      rw [Rat.div_def, ← Rat.neg_mul]; rfl
    have h16 : (1 : Rat) / 6 = ((1 : Int) : Rat) / ((6 : Int) : Rat) := rfl
    have h31 : (31 : Rat) / 1230 = ((31 : Int) : Rat) / ((1230 : Int) : Rat) := rfl
    rw [hneg, h16, h31, rat_add_div 1 6 (-29) 205 (by decide) (by decide)]
    exact rat_div_eq_of_mul_eq _ _ 31 1230
      (rat_ne_zero_of_pos (by decide)) (rat_ne_zero_of_pos (by decide)) rfl
  · exact rat_div_lt_of_mul_lt 1 40 31 1230 (by decide) (by decide) (by decide)

end MUB.ApproxTripleFloor
