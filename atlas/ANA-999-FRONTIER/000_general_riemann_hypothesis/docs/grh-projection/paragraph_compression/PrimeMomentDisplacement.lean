import Init

set_option autoImplicit false

/-!
Rational displacement and the control series for poles at `1 / 4` and `3 / 4`.

`D σ = (σ - 1 / 2) ^ 2` and `Z u` means `u = 0`. The pair `[1 / 4, 3 / 4]`
is closed under `σ ↦ 1 - σ`, has mean `1 / 2`, and has total squared
displacement `1 / 8`. Reflection does not force `Z (D σ)`.

At center `2`, `c n = (4 / 7) ^ (n + 1) + (4 / 5) ^ (n + 1)`.
`c n * (5 / 4) ^ (n + 1) = (5 / 7) ^ (n + 1) + 1 ≤ 2`, so
`c n ≤ 2 * (4 / 5) ^ (n + 1)` and `c n ≥ (4 / 5) ^ (n + 1)`.
The nearer pole is `3 / 4`, at distance `5 / 4` from `2`, and `1 / (5 / 4) = 4 / 5`.
`2 ^ (1 / n) → 1` would turn that two-sided bound into `limsup c n ^ (1 / n) = 4 / 5`.
That limit is not a theorem here.

`unit_circle_edge` is the distance `sqDist 1 0 2 0 = 1`. It is not a root bound.
With `fiveFourths_outside_unit`, the point `3 / 4` lies outside the circle of
radius `1` about `2`, so that comparison does not exclude `[1 / 4, 3 / 4]`.
No estimate uniform in `t` or the conductor is claimed.
`σ > 1 / 2` alone does not give `(σ - 2) ^ 2 < (3 / 2) ^ 2`. The open disk on
the real line is `1 / 2 < σ < 7 / 2` (`real_disk_iff`). `σ = 4` is the counterexample.

`fourFifths_gt_twoThirds` proves `4 / 5 > 2 / 3` and is a separate comparison.
The first missing inequality is `coefficientRootLeTwoThirds`: the prime-moment
magnitude bound `(a n).abs ≤ 2 * (2 / 3) ^ (n + 1)`. A root strictly between `2 / 3` and
`4 / 5` is a weaker gap. Radius about `2` is `1 / ρ`. For such a root it lies
strictly between `5 / 4` and `3 / 2`, so it misses points of `(1 / 2, 1)`.
`coefficientRootLeTwoThirds` is not a theorem.
-/

namespace GRH.PrimeMomentDisplacement

def D (σ : Rat) : Rat := (σ - (1 : Rat) / 2) ^ 2

abbrev Z (u : Rat) : Prop := u = 0

/-- Real-part case of `J(σ) = 1 - σ`. Not an archive star or retraction. -/
def reflectReal (σ : Rat) : Rat := 1 - σ

def offPair : List Rat := [(1 : Rat) / 4, (3 : Rat) / 4]

def pairMean (ts : List Rat) : Rat := ts.sum / (ts.length : Rat)

def totalSqDisp (ts : List Rat) : Rat := (ts.map D).sum

def c (n : Nat) : Rat :=
  ((4 : Rat) / 7) ^ (n + 1) + ((4 : Rat) / 5) ^ (n + 1)

/-- Squared distance with rational real and imaginary parts. -/
def sqDist (re im re' im' : Rat) : Rat :=
  (re - re') ^ 2 + (im - im') ^ 2

/-- Not a theorem. The first missing inequality is this `2 / 3` coefficient bound.
A root merely less than `4 / 5` is a different, weaker gap.
The prime-moment sequence is not supplied here. -/
def coefficientRootLeTwoThirds (a : Nat → Rat) : Prop :=
  ∀ n, (a n).abs ≤ 2 * ((2 : Rat) / 3) ^ (n + 1)

/-- Negative coefficients must satisfy the same magnitude bound. -/
example : ¬ coefficientRootLeTwoThirds (fun _ => -2) := by
  intro h
  exact (by with_unfolding_all decide : ¬ ((-2 : Rat).abs ≤ 2 * ((2 : Rat) / 3) ^ (0 + 1))) (h 0)

theorem on_line_displacement : Z (D ((1 : Rat) / 2)) := by
  unfold Z D
  with_unfolding_all decide

theorem reflection_does_not_force_Z :
    reflectReal ((1 : Rat) / 4) = (3 : Rat) / 4 ∧
      reflectReal ((3 : Rat) / 4) = (1 : Rat) / 4 ∧
      pairMean offPair = (1 : Rat) / 2 ∧
      totalSqDisp offPair = (1 : Rat) / 8 ∧
      ¬ Z (D ((1 : Rat) / 4)) ∧
      ¬ Z (D ((3 : Rat) / 4)) := by
  unfold reflectReal pairMean totalSqDisp offPair D Z
  with_unfolding_all decide

theorem c_scaled_zero :
    c 0 * ((5 : Rat) / 4) ^ (0 + 1) = ((5 : Rat) / 7) ^ (0 + 1) + 1 := by
  unfold c
  with_unfolding_all decide

theorem c_scaled_one :
    c 1 * ((5 : Rat) / 4) ^ (1 + 1) = ((5 : Rat) / 7) ^ (1 + 1) + 1 := by
  unfold c
  with_unfolding_all decide

theorem c_scaled (n : Nat) :
    c n * ((5 : Rat) / 4) ^ (n + 1) = ((5 : Rat) / 7) ^ (n + 1) + 1 := by
  unfold c
  rw [Rat.add_mul]
  have h7 : ((4 : Rat) / 7) * ((5 : Rat) / 4) = (5 : Rat) / 7 := by
    with_unfolding_all decide
  have h5 : ((4 : Rat) / 5) * ((5 : Rat) / 4) = 1 := by
    with_unfolding_all decide
  have hL : ((4 : Rat) / 7) ^ (n + 1) * ((5 : Rat) / 4) ^ (n + 1) =
      ((5 : Rat) / 7) ^ (n + 1) := by
    rw [← Lean.Grind.CommSemiring.mul_pow, h7]
  have hR : ((4 : Rat) / 5) ^ (n + 1) * ((5 : Rat) / 4) ^ (n + 1) = 1 := by
    rw [← Lean.Grind.CommSemiring.mul_pow, h5, Lean.Grind.Semiring.one_pow]
  rw [hL, hR]

theorem pow_le_one {r : Rat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : Nat) : r ^ k ≤ 1 := by
  induction k with
  | zero =>
    rw [Rat.pow_zero]
    exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ]
    have hmul : r ^ k * r ≤ r ^ k * 1 :=
      Rat.mul_le_mul_of_nonneg_left hr1 (Rat.pow_nonneg hr0)
    rw [Rat.mul_one] at hmul
    exact Rat.le_trans hmul ih

theorem scaled_le_two (n : Nat) : ((5 : Rat) / 7) ^ (n + 1) + 1 ≤ 2 := by
  have hunit : (0 : Rat) ≤ (5 : Rat) / 7 ∧ (5 : Rat) / 7 ≤ 1 := by
    with_unfolding_all decide
  have hpow : ((5 : Rat) / 7) ^ (n + 1) ≤ 1 := pow_le_one hunit.1 hunit.2 (n + 1)
  have hsum : ((5 : Rat) / 7) ^ (n + 1) + 1 ≤ 1 + 1 := (Rat.add_le_add_right).2 hpow
  have htwo : (1 : Rat) + 1 = 2 := by with_unfolding_all decide
  rw [htwo] at hsum
  exact hsum

theorem c_le_two_mul (n : Nat) : c n ≤ 2 * ((4 : Rat) / 5) ^ (n + 1) := by
  have hscaled : c n * ((5 : Rat) / 4) ^ (n + 1) ≤ 2 := by
    rw [c_scaled]
    exact scaled_le_two n
  have hpos : (0 : Rat) < ((4 : Rat) / 5) ^ (n + 1) :=
    Rat.pow_pos (n := n + 1) (by with_unfolding_all decide : (0 : Rat) < (4 : Rat) / 5)
  have hmul := Rat.mul_le_mul_of_nonneg_right hscaled (Rat.le_of_lt hpos)
  rw [Rat.mul_assoc] at hmul
  have hone : ((5 : Rat) / 4) ^ (n + 1) * ((4 : Rat) / 5) ^ (n + 1) = 1 := by
    rw [← Lean.Grind.CommSemiring.mul_pow]
    have hinv : ((5 : Rat) / 4) * ((4 : Rat) / 5) = 1 := by with_unfolding_all decide
    rw [hinv, Lean.Grind.Semiring.one_pow]
  rw [hone, Rat.mul_one] at hmul
  exact hmul

theorem c_ge_four_fifths (n : Nat) : ((4 : Rat) / 5) ^ (n + 1) ≤ c n := by
  unfold c
  rw [Rat.le_add_iff_sub_le, Rat.sub_self]
  exact Rat.pow_nonneg (by with_unfolding_all decide : (0 : Rat) ≤ (4 : Rat) / 7)

theorem c_two_sided (n : Nat) :
    ((4 : Rat) / 5) ^ (n + 1) ≤ c n ∧ c n ≤ 2 * ((4 : Rat) / 5) ^ (n + 1) :=
  ⟨c_ge_four_fifths n, c_le_two_mul n⟩

theorem quarter_distances :
    (2 : Rat) - (3 : Rat) / 4 = (5 : Rat) / 4 ∧
      (2 : Rat) - (1 : Rat) / 4 = (7 : Rat) / 4 ∧
      (1 : Rat) / ((5 : Rat) / 4) = (4 : Rat) / 5 ∧
      (5 : Rat) / 4 < (7 : Rat) / 4 := by
  with_unfolding_all decide

theorem fourFifths_gt_twoThirds : (2 : Rat) / 3 < (4 : Rat) / 5 := by
  with_unfolding_all decide

theorem fiveFourths_outside_unit : (1 : Rat) < (2 : Rat) - (3 : Rat) / 4 := by
  rw [quarter_distances.1]
  with_unfolding_all decide

theorem fiveFourths_inside_threeHalves : (2 : Rat) - (3 : Rat) / 4 < (3 : Rat) / 2 := by
  rw [quarter_distances.1]
  with_unfolding_all decide

/-- Real part `1` lies on the circle of radius `1` about `2`. A distance, not a root bound. -/
theorem unit_circle_edge : sqDist 1 0 2 0 = 1 := by
  unfold sqDist
  with_unfolding_all decide

theorem neg_lt_zero_of_pos {y : Rat} (hy : 0 < y) : -y < 0 := by
  rw [← Rat.neg_zero]
  exact (Rat.neg_lt_neg_iff).2 hy

theorem abs_lt_iff {x y : Rat} (hy : 0 < y) : x.abs < y ↔ -y < x ∧ x < y := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [Rat.abs_of_nonneg hx] at h
      exact ⟨Std.lt_of_lt_of_le (neg_lt_zero_of_pos hy) hx, h⟩
    · have hx' : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
      rw [Rat.abs_of_nonpos hx'] at h
      refine ⟨?_, Std.lt_of_le_of_lt hx' hy⟩
      have hneg : -y < -(-x) := (Rat.neg_lt_neg_iff).2 h
      rw [Rat.neg_neg] at hneg
      exact hneg
  · intro ⟨hlo, hhi⟩
    by_cases hx : 0 ≤ x
    · rw [Rat.abs_of_nonneg hx]
      exact hhi
    · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx))]
      have hneg : -x < -(-y) := (Rat.neg_lt_neg_iff).2 hlo
      rw [Rat.neg_neg] at hneg
      exact hneg

theorem sq_abs (x : Rat) : x ^ 2 = x.abs ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx]
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx)), Lean.Grind.Semiring.pow_two,
      Lean.Grind.Semiring.pow_two, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem sq_lt_sq_of_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 < y) (h : x < y) :
    x ^ 2 < y ^ 2 := by
  rw [Lean.Grind.Semiring.pow_two, Lean.Grind.Semiring.pow_two]
  have h1 : x * x ≤ y * x := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h) hx
  have h2 : y * x < y * y := Rat.mul_lt_mul_of_pos_left h hy
  exact Std.lt_of_le_of_lt h1 h2

theorem sq_le_sq_of_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  rw [Lean.Grind.Semiring.pow_two, Lean.Grind.Semiring.pow_two]
  have h1 : x * x ≤ y * x := Rat.mul_le_mul_of_nonneg_right h hx
  have h2 : y * x ≤ y * y := Rat.mul_le_mul_of_nonneg_left h hy
  exact Rat.le_trans h1 h2

theorem sq_lt_of_abs_lt {δ r : Rat} (hr : 0 < r) (h : δ.abs < r) : δ ^ 2 < r ^ 2 := by
  rw [sq_abs δ]
  exact sq_lt_sq_of_nonneg Rat.abs_nonneg hr h

theorem sq_le_of_abs_ge {δ r : Rat} (hr : 0 ≤ r) (h : r ≤ δ.abs) : r ^ 2 ≤ δ ^ 2 := by
  rw [sq_abs δ]
  exact sq_le_sq_of_nonneg hr Rat.abs_nonneg h

/-- On the real line, `(σ - 2) ^ 2 < (3 / 2) ^ 2` is the open disk of radius `3 / 2`
about `2`: `1 / 2 < σ < 7 / 2`. `σ > 1 / 2` alone is not enough. -/
theorem real_disk_iff (σ : Rat) :
    (σ - 2) ^ 2 < ((3 : Rat) / 2) ^ 2 ↔ (1 : Rat) / 2 < σ ∧ σ < (7 : Rat) / 2 := by
  have hr : (0 : Rat) < (3 : Rat) / 2 := by with_unfolding_all decide
  have hsum : (3 : Rat) / 2 + 2 = (7 : Rat) / 2 := by with_unfolding_all decide
  have hdif : -((3 : Rat) / 2) + 2 = (1 : Rat) / 2 := by with_unfolding_all decide
  have hshift_hi : σ - 2 < (3 : Rat) / 2 ↔ σ < (7 : Rat) / 2 := by
    rw [Rat.sub_lt_iff, hsum]
  have hshift_lo : -((3 : Rat) / 2) < σ - 2 ↔ (1 : Rat) / 2 < σ := by
    rw [Rat.lt_sub_right_iff_add_lt, hdif]
  constructor
  · intro hsq
    by_cases habslt : (σ - 2).abs < (3 : Rat) / 2
    · have hpair := (abs_lt_iff hr).1 habslt
      exact ⟨(hshift_lo).1 hpair.1, (hshift_hi).1 hpair.2⟩
    · have hge : (3 : Rat) / 2 ≤ (σ - 2).abs := Rat.not_lt.mp habslt
      exact absurd (sq_le_of_abs_ge (Rat.le_of_lt hr) hge) ((Rat.not_le).2 hsq)
  · intro ⟨hlo, hhi⟩
    have habslt : (σ - 2).abs < (3 : Rat) / 2 :=
      (abs_lt_iff hr).2 ⟨(hshift_lo).2 hlo, (hshift_hi).2 hhi⟩
    exact sq_lt_of_abs_lt hr habslt

/-- `σ = 4` is greater than `1 / 2` and outside the disk of radius `3 / 2` about `2`. -/
theorem half_lt_does_not_imply_disk :
    (1 : Rat) / 2 < 4 ∧ ¬ ((4 : Rat) - 2) ^ 2 < ((3 : Rat) / 2) ^ 2 := by
  with_unfolding_all decide

theorem strip_right_in_disk {σ : Rat} (hlo : (1 : Rat) / 2 < σ) (hhi : σ < 1) :
    (σ - 2) ^ 2 < ((3 : Rat) / 2) ^ 2 := by
  have h17 : (1 : Rat) < (7 : Rat) / 2 := by with_unfolding_all decide
  exact (real_disk_iff σ).2 ⟨hlo, Std.lt_of_lt_of_le hhi (Rat.le_of_lt h17)⟩

theorem equal_imag_sqDist (σ t : Rat) : sqDist σ t 2 t = (σ - 2) ^ 2 := by
  unfold sqDist
  rw [Rat.sub_self]
  have h0 : (0 : Rat) ^ 2 = 0 := by
    rw [Lean.Grind.Semiring.pow_two, Rat.zero_mul]
  rw [h0, Rat.add_zero]

/-- A rational imaginary shift is subtraction on `Rat`. -/
theorem imag_shift_sub (t τ : Rat) : (t + τ) - t = τ := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm τ (-t), ← Rat.add_assoc,
    Rat.add_neg_cancel, Rat.zero_add]

theorem control_not_two_thirds : ¬ coefficientRootLeTwoThirds c := by
  intro h
  have h0 := h 0
  rw [show (c 0).abs = c 0 by with_unfolding_all decide] at h0
  unfold c at h0
  rw [Rat.pow_one, Rat.pow_one, Rat.pow_one] at h0
  have hfail : ¬ ((4 : Rat) / 7 + (4 : Rat) / 5 ≤ 2 * ((2 : Rat) / 3)) := by
    with_unfolding_all decide
  exact hfail h0

end GRH.PrimeMomentDisplacement

#print axioms GRH.PrimeMomentDisplacement.c_two_sided
#print axioms GRH.PrimeMomentDisplacement.reflection_does_not_force_Z
#print axioms GRH.PrimeMomentDisplacement.control_not_two_thirds
#print axioms GRH.PrimeMomentDisplacement.real_disk_iff
