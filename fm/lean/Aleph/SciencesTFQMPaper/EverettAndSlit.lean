/-
Everett Galois counterexample, slit duality, and eraser reversal.
Lean 4.35.0. Local FiniteQM plus Init only. No Mathlib, no sorry,
no native_decide, no Classical.choice.

holds_on (Terms): the integer statements below.
Does NOT establish: Gleason for d ≥ 3, Stone, continuum Born, or I₃ as a
general interference theorem. AuthorityEffect: None.
-/

structure ZSqrt2 where
  re : Int
  sq : Int
deriving DecidableEq, Repr

namespace ZSqrt2

def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.re + y.re, x.sq + y.sq⟩

def mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.re * y.re + 2 * x.sq * y.sq, x.re * y.sq + x.sq * y.re⟩

def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.re, -x.sq⟩

def ofRat (q : Int) : ZSqrt2 := ⟨q, 0⟩

end ZSqrt2

theorem zsqrt2_conj_add (x y : ZSqrt2) :
    (x.add y).conj = x.conj.add y.conj := by
  cases x
  cases y
  simp [ZSqrt2.conj, ZSqrt2.add, Int.neg_add]

theorem zsqrt2_conj_mul (x y : ZSqrt2) :
    (x.mul y).conj = x.conj.mul y.conj := by
  cases x
  cases y
  simp [ZSqrt2.conj, ZSqrt2.mul, Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm]

theorem zsqrt2_conj_fixes_rational (q : Int) :
    (ZSqrt2.ofRat q).conj = ZSqrt2.ofRat q := by
  simp [ZSqrt2.conj, ZSqrt2.ofRat, Int.neg_zero]

/-- Cleared square of `(-3) + (-8)√2`, its conjugate, and the denominator `17² = 289`. -/
theorem dw_countermodel_norm_sum :
    (ZSqrt2.mul ⟨-3, -8⟩ ⟨-3, -8⟩) = ⟨137, 48⟩ ∧
    (ZSqrt2.mul ⟨-3, -8⟩ ⟨-3, -8⟩).conj = ⟨137, -48⟩ ∧
    (17 : Int) * 17 = 289 ∧
    (137 : Int) * 137 > 2 * 48 * 48 ∧
    (152 : Int) * 152 > 2 * 48 * 48 := by
  decide

theorem slit_visibility_duality_polynomial (w1 w2 weight coherence : Int) :
    4 * w1 * w2 * coherence + (weight * weight - 4 * w1 * w2 * coherence) = weight * weight := by
  rw [Int.add_comm]
  exact Int.sub_add_cancel (weight * weight) (4 * w1 * w2 * coherence)

theorem slit_pythagorean_9_1_10 :
    4 * (9 : Int) * 1 * 1 = 36 ∧
    (10 : Int) * 10 - 4 * 9 * 1 * 1 = 64 ∧
    36 + 64 = 100 := by
  decide

theorem slit_noisy_attenuation_gap :
    (9 : Int) + 64 = 73 ∧ 100 - 73 = 27 ∧ 27 > 0 := by
  decide

private theorem pair_square_sum (x y : Int) :
    (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by
  have expand_add : (x + y) * (x + y) = x * x + x * y + (y * x + y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have expand_sub : (x - y) * (x - y) = x * x - x * y - (y * x - y * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  calc
    (x + y) * (x + y) + (x - y) * (x - y)
        = (x * x + x * y + (y * x + y * y)) + (x * x - x * y - (y * x - y * y)) := by
          rw [expand_add, expand_sub]
    _ = 2 * (x * x + y * y) := by
          omega

theorem eraser_marginals_sum_flat (amplitude partner phase : Int) :
    (amplitude + phase * partner) * (amplitude + phase * partner) +
        (amplitude - phase * partner) * (amplitude - phase * partner) =
      2 * (amplitude * amplitude + (phase * phase) * (partner * partner)) := by
  have base := pair_square_sum amplitude (phase * partner)
  have squares : (phase * partner) * (phase * partner) = (phase * phase) * (partner * partner) := by
    rw [Int.mul_assoc, Int.mul_left_comm partner phase partner, ← Int.mul_assoc]
  calc
    (amplitude + phase * partner) * (amplitude + phase * partner) +
        (amplitude - phase * partner) * (amplitude - phase * partner)
        = 2 * (amplitude * amplitude + (phase * partner) * (phase * partner)) := base
    _ = 2 * (amplitude * amplitude + (phase * phase) * (partner * partner)) := by
          rw [squares]

def cnotRecord (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a00, a01, a10, a11) := v
  (a00, a01, a11, a10)

def recordOffdiag (v : Int × Int × Int × Int) : Int :=
  let (a00, a01, a10, a11) := v
  a00 * a10 + a01 * a11

def recordPop (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a00, a01, a10, a11) := v
  (a00 * a00, a01 * a01, a10 * a10, a11 * a11)

def resetEnv (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a00, a01, a10, a11) := v
  (a00 + a01, 0, a10 + a11, 0)

/-- Cleared populations after the rotation with rows `(3, -4)` and `(4, 3)` on `(3, ±4)`.
    Both the matrix and the vector are integers, so the products are numerators over 25
    and the squares are numerators over 625. No section, field, or positivity hypothesis. -/
theorem rotation_population_split :
    ((3 : Int) * 3 + (-4) * 4) = -7 ∧
    ((4 : Int) * 3 + 3 * 4) = 24 ∧
    (-7) * (-7) = 49 ∧
    (24 : Int) * 24 = 576 ∧
    49 + 576 = 625 ∧
    ((3 : Int) * 3 + (-4) * (-4)) = 25 ∧
    ((4 : Int) * 3 + 3 * (-4)) = 0 ∧
    (25 : Int) * 25 + 0 = 625 ∧
    (3 : Int) * 3 = 9 ∧
    (4 : Int) * 4 = 16 ∧
    9 + 16 = 25 ∧
    (2 : Int) * 3 * (-4) * 3 * 4 = -288 ∧
    (2 : Int) * 3 * (-4) * 3 * (-4) = 288 ∧
    (3 : Int) * 3 * 3 * 3 + 4 * 4 * 4 * 4 = 337 ∧
    337 + -288 = 49 ∧
    337 + 288 = 625 := by
  decide

theorem coherent_reversal_restores_offdiag :
    recordOffdiag (3, 0, 4, 0) = 12 ∧
    recordOffdiag (cnotRecord (3, 0, 4, 0)) = 0 ∧
    cnotRecord (cnotRecord (3, 0, 4, 0)) = (3, 0, 4, 0) ∧
    recordOffdiag (cnotRecord (cnotRecord (3, 0, 4, 0))) = 12 ∧
    cnotRecord (resetEnv (recordPop (cnotRecord (3, 0, 4, 0)))) = (9, 0, 0, 16) ∧
    recordPop (3, 0, 4, 0) = (9, 0, 16, 0) ∧
    cnotRecord (resetEnv (recordPop (cnotRecord (3, 0, 4, 0)))) ≠ recordPop (3, 0, 4, 0) := by
  decide
