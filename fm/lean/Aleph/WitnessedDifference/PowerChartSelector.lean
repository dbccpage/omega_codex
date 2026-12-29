import WitnessedDifference.TwoMoves

/-!
# Which power chart keeps weight under two-sector mixing (DER-12300)

Core only. Milestone 3, sub-derivation 3.6 of
`dag/derivations/08_spine/milestones/top_ten_milestones.md`, together with the first piece of
the IMG-03 slice Jeremy approved on 2026-11-17. Nothing is copied from a legacy repository.

## The comparison class, pinned

* **Carrier.** Two sectors, each an integer: a state is a pair `(a, b) : Int × Int`.
* **Chart.** The weighted power gauge `G w₀ w₁ p (a, b) = w₀ |a|^p + w₁ |b|^p`, with natural
  exponent `p` and integer weights. The class of the selector is `p ≥ 1` and `w₀, w₁ > 0`.
* **Mixing map.** The two-sector exchange `H (a, b) = (a + b, a - b)`. It is reversible over
  the rationals (`H (H x) = 2 x`, `mix_twice`) but not onto the integer carrier
  (`mix_not_onto`).
* **Weight keeping.** `G (H x) = c · G x` for every state `x`, for one integer scale `c`
  (`KeepsWeight`). It is required for all states, not for a chosen family.

## What is proved

* `selector`: inside the class, the chart keeps weight under `H` exactly when the weights are
  equal and `p = 2`; the scale is then forced to be `2` (`keeping_forces_scale_two`).
* Countermodels at each edge of the class: L1 (`l1_does_not_keep`), unequal weights
  (`unequal_squares_do_not_keep`), exponent `0` (`zero_exponent_keeps`: the constant gauge
  keeps weight trivially), zero weights (`zero_weights_keep`), and a mixing class with only the
  swap, which keeps every symmetric power and so selects no exponent
  (`swap_selects_no_exponent`).
* The comparison with OWE-14/15/16. With equal weights and scale 2, weight keeping under `H`
  is the parallelogram law of the one-sector gauge (`keeps_iff_parallelogram`). The exponent-2
  gauge on the integer line is a `TwoMoves.Comparison` (`squareComparison`) whose capacity
  conservation holds (`square_capacity_conservation`, the law of OWE-15 inside this class) and
  hence, by DER-82's `law_implies_reciprocity`, its reciprocity (the law of OWE-14 inside this
  class). OWE-16 does not follow: `H` is not onto the integers and no unit scale keeps weight
  (`no_unit_scale`), so a normalised exchange needs a scalar outside the integer carrier.
* Four-point check on Gaussian integers (IMG-03 names cyclic C4 phases): the four-point
  character transform with phase `i` multiplies the sum of squared moduli by `4`
  (`c4_parseval`), and L1 of the real parts is not multiplied by any fixed scale
  (`c4_l1_not_scaled`).

None of this discharges OWE-14, OWE-15, OWE-16 or IMG-03 in their own scope: OWE-15 is about the
counting cost, which violates the law (DER-85). The selector rests on one term, that a readout
must keep weight under the mixing map; that term is OWE-10300 and stays open.
-/

namespace WitnessedDifference.PowerChartSelector

/-! ## The chart and the mixing map -/

/-- `|x|^p` as an integer. -/
def absPow (x : Int) (p : Nat) : Int := ((x.natAbs ^ p : Nat) : Int)

/-- The weighted power gauge on two sectors. -/
def G (w₀ w₁ : Int) (p : Nat) (a b : Int) : Int := w₀ * absPow a p + w₁ * absPow b p

/-- Weight keeping under the exchange `(a, b) ↦ (a + b, a - b)` with scale `c`. -/
def KeepsWeightAt (w₀ w₁ : Int) (p : Nat) (c : Int) : Prop :=
  ∀ a b : Int, G w₀ w₁ p (a + b) (a - b) = c * G w₀ w₁ p a b

/-- Weight keeping under the exchange with some integer scale. -/
def KeepsWeight (w₀ w₁ : Int) (p : Nat) : Prop := ∃ c : Int, KeepsWeightAt w₀ w₁ p c

/-- The parallelogram law of a one-sector gauge. -/
def Parallelogram (f : Int → Int) : Prop :=
  ∀ a b : Int, f (a + b) + f (a - b) = 2 * (f a + f b)

theorem mix_twice (a b : Int) : ((a + b) + (a - b), (a + b) - (a - b)) = (2 * a, 2 * b) := by
  have h1 : (a + b) + (a - b) = 2 * a := by omega
  have h2 : (a + b) - (a - b) = 2 * b := by omega
  rw [h1, h2]

theorem mix_not_onto : ¬ ∃ a b : Int, a + b = 1 ∧ a - b = 0 := by
  intro ⟨a, b, h1, h2⟩
  omega

/-! ## Small values of the chart -/

theorem absPow_zero_left (p : Nat) (hp : 1 ≤ p) : absPow 0 p = 0 := by
  unfold absPow
  have : (0 : Int).natAbs = 0 := rfl
  rw [this, Nat.zero_pow (by omega)]
  rfl

theorem absPow_one (p : Nat) : absPow 1 p = 1 := by
  unfold absPow
  have : (1 : Int).natAbs = 1 := rfl
  rw [this, Nat.one_pow]
  rfl

theorem absPow_neg_one (p : Nat) : absPow (-1) p = 1 := by
  unfold absPow
  have : (-1 : Int).natAbs = 1 := rfl
  rw [this, Nat.one_pow]
  rfl

theorem absPow_two (p : Nat) : absPow 2 p = ((2 ^ p : Nat) : Int) := by
  unfold absPow
  rfl

theorem absPow_sq (x : Int) : absPow x 2 = x * x := by
  unfold absPow
  rw [Nat.pow_two]
  exact Int.natAbs_mul_self

theorem absPow_exp_zero (x : Int) : absPow x 0 = 1 := by
  unfold absPow
  rw [Nat.pow_zero]
  rfl

/-! ## Exponent 2 with equal weights keeps weight, with scale 2 -/

theorem square_identity (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  have h : (a + b) * (a + b) + (a - b) * (a - b) = (a * a + b * b) + (a * a + b * b) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    omega
  rw [h]
  omega

theorem equal_squares_keep (w : Int) : KeepsWeightAt w w 2 2 := by
  intro a b
  unfold G
  rw [absPow_sq, absPow_sq, absPow_sq, absPow_sq]
  have h := square_identity a b
  have e1 : w * ((a + b) * (a + b)) + w * ((a - b) * (a - b))
      = w * ((a + b) * (a + b) + (a - b) * (a - b)) := (Int.mul_add _ _ _).symm
  have e2 : w * (a * a) + w * (b * b) = w * (a * a + b * b) := (Int.mul_add _ _ _).symm
  rw [e1, e2, h, Int.mul_left_comm]

/-! ## The selector -/

/-- Inside the class, a chart that keeps weight has scale 2 and equal weights. -/
theorem keeping_forces_scale_two (w₀ w₁ : Int) (p : Nat) (c : Int) (hp : 1 ≤ p)
    (h0 : 0 < w₀) (h1 : 0 < w₁) (h : KeepsWeightAt w₀ w₁ p c) : c = 2 ∧ w₀ = w₁ := by
  have e10 := h 1 0
  have e01 := h 0 1
  have s1 : (1 : Int) + 0 = 1 := rfl
  have s2 : (1 : Int) - 0 = 1 := rfl
  have s3 : (0 : Int) + 1 = 1 := rfl
  have s4 : (0 : Int) - 1 = -1 := rfl
  rw [s1, s2] at e10
  rw [s3, s4] at e01
  unfold G at e10 e01
  rw [absPow_one, absPow_zero_left p hp] at e10
  rw [absPow_one, absPow_neg_one, absPow_zero_left p hp] at e01
  -- e10 : w₀ * 1 + w₁ * 1 = c * (w₀ * 1 + w₁ * 0)
  -- e01 : w₀ * 1 + w₁ * 1 = c * (w₀ * 0 + w₁ * 1)
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at e10 e01
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, Int.zero_mul] at e10
    omega
  have hw : w₀ = w₁ := by
    have : c * w₀ = c * w₁ := by rw [← e10, ← e01]
    exact Int.eq_of_mul_eq_mul_left hc0 this
  subst hw
  have hc : c * w₀ = 2 * w₀ := by rw [← e10]; omega
  exact ⟨Int.eq_of_mul_eq_mul_right (by omega) hc, rfl⟩

theorem two_pow_eq_four (p : Nat) (h : 2 ^ p = 4) : p = 2 := by
  match p, h with
  | 0, h => exact absurd h (by decide)
  | 1, h => exact absurd h (by decide)
  | 2, _ => rfl
  | q + 3, h =>
      have : 2 ^ (q + 3) = 2 ^ q * 8 := by rw [Nat.pow_add]
      have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      omega

/-- Inside the class, a chart that keeps weight has exponent 2. -/
theorem keeping_forces_exponent_two (w : Int) (p : Nat) (hp : 1 ≤ p) (hw : 0 < w)
    (h : KeepsWeightAt w w p 2) : p = 2 := by
  have e := h 1 1
  have s1 : (1 : Int) + 1 = 2 := rfl
  have s2 : (1 : Int) - 1 = 0 := rfl
  rw [s1, s2] at e
  unfold G at e
  rw [absPow_two, absPow_zero_left p hp, absPow_one] at e
  simp only [Int.mul_zero, Int.add_zero, Int.mul_one] at e
  -- e : w * ↑(2 ^ p) = 2 * (w + w)
  have e' : w * ((2 ^ p : Nat) : Int) = w * 4 := by rw [e]; omega
  have h4 : ((2 ^ p : Nat) : Int) = ((4 : Nat) : Int) := Int.eq_of_mul_eq_mul_left (by omega) e'
  exact two_pow_eq_four p (Int.ofNat.inj h4)

/-- **The conditional power-chart selector.** For exponent `p ≥ 1` and positive weights, the
two-sector power chart keeps weight under the exchange `(a, b) ↦ (a + b, a - b)` if and only if
its weights are equal and `p = 2`. -/
theorem selector (w₀ w₁ : Int) (p : Nat) (hp : 1 ≤ p) (h0 : 0 < w₀) (h1 : 0 < w₁) :
    KeepsWeight w₀ w₁ p ↔ w₀ = w₁ ∧ p = 2 := by
  constructor
  · intro ⟨c, hc⟩
    have ⟨hc2, hw⟩ := keeping_forces_scale_two w₀ w₁ p c hp h0 h1 hc
    subst hc2
    subst hw
    exact ⟨rfl, keeping_forces_exponent_two w₀ p hp h0 hc⟩
  · intro ⟨hw, hp2⟩
    subst hw
    subst hp2
    exact ⟨2, equal_squares_keep w₀⟩

/-! ## Countermodels at the edges of the class -/

/-- L1 does not keep weight under the exchange. -/
theorem l1_does_not_keep : ¬ KeepsWeight 1 1 1 := by
  intro h
  have := (selector 1 1 1 (by decide) (by decide) (by decide)).mp h
  exact absurd this.2 (by decide)

/-- Unequal weights on squares do not keep weight. -/
theorem unequal_squares_do_not_keep : ¬ KeepsWeight 1 2 2 := by
  intro h
  have := (selector 1 2 2 (by decide) (by decide) (by decide)).mp h
  exact absurd this.1 (by decide)

/-- Exponent 0 is outside the class: the gauge is constant and keeps weight with scale 1. -/
theorem zero_exponent_keeps (w₀ w₁ : Int) : KeepsWeightAt w₀ w₁ 0 1 := by
  intro a b
  unfold G
  rw [absPow_exp_zero, absPow_exp_zero, absPow_exp_zero, absPow_exp_zero, Int.one_mul]

/-- Zero weights are outside the class: the zero gauge keeps weight at every exponent. -/
theorem zero_weights_keep (p : Nat) : KeepsWeightAt 0 0 p 0 := by
  intro a b
  unfold G
  simp only [Int.zero_mul, Int.add_zero]

/-- The swap `(a, b) ↦ (b, a)` keeps every equal-weight power chart, with scale 1. -/
theorem swap_keeps (w : Int) (p : Nat) (a b : Int) : G w w p b a = G w w p a b := by
  unfold G
  exact Int.add_comm _ _

/-- With only the swap as mixing map, exponent 1 and exponent 3 both keep weight: the swap
selects no exponent. -/
theorem swap_selects_no_exponent :
    (∀ a b : Int, G 1 1 1 b a = G 1 1 1 a b) ∧ (∀ a b : Int, G 1 1 3 b a = G 1 1 3 a b) :=
  ⟨swap_keeps 1 1, swap_keeps 1 3⟩

/-- In the class, the scale is forced to 2; so no unit scale keeps weight. -/
theorem no_unit_scale (w₀ w₁ : Int) (p : Nat) (hp : 1 ≤ p) (h0 : 0 < w₀) (h1 : 0 < w₁) :
    ¬ KeepsWeightAt w₀ w₁ p 1 := by
  intro h
  have := (keeping_forces_scale_two w₀ w₁ p 1 hp h0 h1 h).1
  exact absurd this (by decide)

/-! ## Comparison with OWE-14 and OWE-15 -/

/-- With equal weights and scale 2, weight keeping under the exchange is the parallelogram
law of the one-sector gauge `x ↦ w |x|^p`. -/
theorem keeps_iff_parallelogram (w : Int) (p : Nat) :
    KeepsWeightAt w w p 2 ↔ Parallelogram (fun x => w * absPow x p) := by
  constructor
  · intro h a b
    exact h a b
  · intro h a b
    exact h a b

/-- The exponent-2 gauge on the integer line, as a `TwoMoves.Comparison` with cost `|x|`. -/
def squareComparison : WitnessedDifference.TwoMoves.Comparison where
  Carrier := Int
  zero := 0
  add := fun u v => u + v
  neg := fun u => -u
  smul := fun n u => n * u
  cost := fun u => (u.natAbs : Int)
  add_assoc := fun u v w => Int.add_assoc u v w
  add_comm := fun u v => Int.add_comm u v
  zero_add := fun u => Int.zero_add u
  add_zero := fun u => Int.add_zero u
  add_neg := fun u => Int.add_right_neg u
  neg_add := fun u => Int.add_left_neg u
  neg_neg := fun u => Int.neg_neg u
  neg_add_distr := fun u v => Int.neg_add
  smul_zero := fun u => Int.zero_mul u
  smul_one := fun u => Int.one_mul u
  smul_add := fun a b u => Int.add_mul a b u
  smul_neg_one := fun u => by show -1 * u = -u; omega
  cost_zero := rfl
  nonneg := fun u => by omega
  cost_neg := fun u => by show ((-u).natAbs : Int) = (u.natAbs : Int); rw [Int.natAbs_neg]
  double := fun u => by show ((u + u).natAbs : Int) = 2 * (u.natAbs : Int); omega

theorem squareComparison_N (u : Int) : squareComparison.N u = u * u := by
  show (u.natAbs : Int) * (u.natAbs : Int) = u * u
  exact Int.natAbs_mul_self' u

/-- The law of OWE-15 holds inside this class: capacity conservation for the exponent-2
gauge on the integer line. -/
theorem square_capacity_conservation : squareComparison.CapacityConservation := by
  intro (u : Int) (v : Int)
  show squareComparison.N (u + v) + squareComparison.N (u + -v) = 2 * (squareComparison.N u + squareComparison.N v)
  rw [squareComparison_N, squareComparison_N, squareComparison_N, squareComparison_N]
  show (u + v) * (u + v) + (u + -v) * (u + -v) = 2 * (u * u + v * v)
  rw [← Int.sub_eq_add_neg]
  exact square_identity u v

/-- The law of OWE-14 holds inside this class, by DER-82's `law_implies_reciprocity`. -/
theorem square_reciprocity : squareComparison.Reciprocity :=
  WitnessedDifference.TwoMoves.law_implies_reciprocity squareComparison square_capacity_conservation

/-! ## Four-point check on Gaussian integers -/

/-- A Gaussian integer `re + im i`. -/
structure GI where
  re : Int
  im : Int

def GI.add (x y : GI) : GI := ⟨x.re + y.re, x.im + y.im⟩
def GI.neg (x : GI) : GI := ⟨-x.re, -x.im⟩
/-- Multiplication by `i`. -/
def GI.rot (x : GI) : GI := ⟨-x.im, x.re⟩
/-- Squared modulus. -/
def GI.norm (x : GI) : Int := x.re * x.re + x.im * x.im

/-- The four-point character transform with phase `i`: `F k = Σ_j i^(j k) x_j`. -/
def F0 (x0 x1 x2 x3 : GI) : GI := (x0.add x1).add (x2.add x3)
def F1 (x0 x1 x2 x3 : GI) : GI := (x0.add x1.rot).add (x2.neg.add x3.rot.neg)
def F2 (x0 x1 x2 x3 : GI) : GI := (x0.add x1.neg).add (x2.add x3.neg)
def F3 (x0 x1 x2 x3 : GI) : GI := (x0.add x1.rot.neg).add (x2.neg.add x3.rot)

/-- The four-point transform multiplies the sum of squared moduli by 4. -/
theorem c4_parseval (x0 x1 x2 x3 : GI) :
    (F0 x0 x1 x2 x3).norm + (F1 x0 x1 x2 x3).norm + (F2 x0 x1 x2 x3).norm
      + (F3 x0 x1 x2 x3).norm
      = 4 * (x0.norm + x1.norm + x2.norm + x3.norm) := by
  obtain ⟨a0, b0⟩ := x0
  obtain ⟨a1, b1⟩ := x1
  obtain ⟨a2, b2⟩ := x2
  obtain ⟨a3, b3⟩ := x3
  simp only [F0, F1, F2, F3, GI.add, GI.neg, GI.rot, GI.norm]
  have h : ∀ t : Int, 4 * t = t + t + t + t := fun t => by omega
  rw [h]
  simp only [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
  omega

/-- L1 of the real parts is not multiplied by any fixed scale under the four-point transform:
the unit at position 0 goes to four units, the constant vector to one entry of 4. -/
theorem c4_l1_not_scaled :
    ¬ ∃ c : Int, ∀ x0 x1 x2 x3 : GI,
      ((F0 x0 x1 x2 x3).re.natAbs + (F1 x0 x1 x2 x3).re.natAbs + (F2 x0 x1 x2 x3).re.natAbs
        + (F3 x0 x1 x2 x3).re.natAbs : Int)
        = c * (x0.re.natAbs + x1.re.natAbs + x2.re.natAbs + x3.re.natAbs : Int) := by
  intro ⟨c, h⟩
  have e1 := h ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
  have e2 := h ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩
  simp only [F0, F1, F2, F3, GI.add, GI.neg, GI.rot] at e1 e2
  have v1 : (4 : Int) = c * 1 := by simpa using e1
  have v2 : (4 : Int) = c * 4 := by simpa using e2
  omega

end WitnessedDifference.PowerChartSelector
