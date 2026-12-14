import Aleph.«1.2.0.0.68.StagingRecovery»
import Aleph.«1.1.0.0.34.GaussianIntQuantumReadout»
import WitnessedDifference.DaggerObserverPairing

/-!
# One Way of Seeing — bridge: pair scalars, readouts, and one mechanism

The pair type for `a + b√2`, the readout non-uniqueness (S5), the bridge between the
two-sector capacity, DER-61's pairing, DER-62's identities and the moves (S8), and
the finite forms of the three negative boundaries.
-/

namespace OmegaCodex.Bridge

open OmegaCodex.Core OmegaCodex.Recovery

/-! ## The pair type for `a + b√2` -/

structure Rt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def rt2zero : Rt2 := ⟨0, 0⟩
def rt2one : Rt2 := ⟨1, 0⟩
def sqrt2 : Rt2 := ⟨0, 1⟩
def rt2add (x y : Rt2) : Rt2 := ⟨x.a + y.a, x.b + y.b⟩
def rt2sub (x y : Rt2) : Rt2 := ⟨x.a - y.a, x.b - y.b⟩
def rt2mul (x y : Rt2) : Rt2 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
def rt2conj (x : Rt2) : Rt2 := ⟨x.a, - x.b⟩
def rt2double (x : Rt2) : Rt2 := ⟨2 * x.a, 2 * x.b⟩

/-- Positivity of `a + b√2`, decided by integer comparisons only. -/
def rt2pos (x : Rt2) : Prop :=
  (0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
  (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))

instance (x : Rt2) : Decidable (rt2pos x) :=
  inferInstanceAs (Decidable ((0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
    (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))))

def rt2lt (x y : Rt2) : Prop := rt2pos (rt2sub y x)

instance (x y : Rt2) : Decidable (rt2lt x y) := inferInstanceAs (Decidable (rt2pos (rt2sub y x)))

theorem sqrt2_squares_to_two : rt2mul sqrt2 sqrt2 = ⟨2, 0⟩ := by decide

theorem conj_involutive (x : Rt2) : rt2conj (rt2conj x) = x := by
  cases x
  simp only [rt2conj, Int.neg_neg]

theorem sqrt2_times (x : Rt2) : rt2mul sqrt2 x = ⟨2 * x.b, x.a⟩ := by
  cases x with
  | mk p q =>
    simp only [rt2mul, sqrt2, Rt2.mk.injEq]
    constructor <;> omega

theorem rt2double_add (x y : Rt2) :
    rt2add (rt2double x) (rt2double y) = rt2double (rt2add x y) := by
  cases x
  cases y
  simp only [rt2add, rt2double, Rt2.mk.injEq]
  constructor <;> omega

/-! ## S5: readouts on pair scalars -/

/-- The quadratic readout on a pair scalar. -/
def gQuad (x : Rt2) : Rt2 := rt2mul x x
/-- The conjugate readout: the square of the conjugate. -/
def gConj (x : Rt2) : Rt2 := rt2mul (rt2conj x) (rt2conj x)
/-- Twice the midpoint mixture of the quadratic and the conjugate readouts. -/
def gMid2 (x : Rt2) : Rt2 := rt2add (gQuad x) (gConj x)

/-- The two-sector comparison on pair scalars, scaled by `√2` instead of divided. -/
def cmpPlus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2add x y)
def cmpMinus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2sub x y)

/-- S5 (quartic). On `(3, 4, 0)/5` the quartic total goes from `337/625 = 1348/2500` to
`9608/10000 = 2402/2500` under the comparison `(7√2/10, −√2/10, 0)`, while the quadratic
total stays `1`. Denominators: `5` before, `10` after. -/
theorem quartic_rival_not_conserved :
    (3 * 3 + 4 * 4 + 0 * 0 : Int) = 25 ∧
    (3 * 3 * (3 * 3) + 4 * 4 * (4 * 4) + 0 * 0 * (0 * 0) : Int) = 337 ∧
    rt2add (gQuad ⟨0, 7⟩) (gQuad ⟨0, -1⟩) = ⟨100, 0⟩ ∧
    rt2add (gQuad (gQuad ⟨0, 7⟩)) (gQuad (gQuad ⟨0, -1⟩)) = ⟨9608, 0⟩ ∧
    (25 * (10 * 10) : Int) = 100 * (5 * 5) ∧
    (337 * (10 * 10 * (10 * 10)) : Int) ≠ 9608 * (5 * 5 * (5 * 5)) ∧
    (337 * 4 : Int) = 1348 ∧ (9608 : Int) = 2402 * 4 := by
  decide

/-- The conjugate state `c = ((−3 − 8√2)/17, (12 − 2√2)/17)`, numerators over 17. -/
def c1 : Rt2 := ⟨-3, -8⟩
def c2 : Rt2 := ⟨12, -2⟩

/-- S5 (conjugate). All three readouts sum to `289/289 = 1`, with distinct sector weights;
the midpoint rule reads `1 + √2 ↦ 3` and `3 + 2√2 ↦ 17` (`gMid2` is twice the midpoint). -/
theorem conjugate_state_divergence :
    gQuad c1 = ⟨137, 48⟩ ∧ gQuad c2 = ⟨152, -48⟩ ∧
    gConj c1 = ⟨137, -48⟩ ∧ gConj c2 = ⟨152, 48⟩ ∧
    rt2add (gQuad c1) (gQuad c2) = ⟨289, 0⟩ ∧ rt2add (gConj c1) (gConj c2) = ⟨289, 0⟩ ∧
    gConj c1 ≠ gQuad c1 ∧
    gMid2 c1 = ⟨274, 0⟩ ∧ gMid2 c2 = ⟨304, 0⟩ ∧ rt2add (gMid2 c1) (gMid2 c2) = ⟨578, 0⟩ ∧
    gMid2 ⟨1, 1⟩ = ⟨6, 0⟩ ∧ gMid2 ⟨3, 2⟩ = ⟨34, 0⟩ ∧ (6 * 6 : Int) ≠ 2 * 34 := by
  decide

/-- S5 (order). `0 < √2 − 1 < 1` while the conjugate readout gives `3 + 2√2 > 1` and the
midpoint gives `3 > 1`. -/
theorem conjugate_readout_reverses_order :
    rt2pos ⟨-1, 1⟩ ∧ rt2lt ⟨-1, 1⟩ ⟨1, 0⟩ ∧
    gConj ⟨-1, 1⟩ = ⟨3, 2⟩ ∧ gConj ⟨1, 0⟩ = ⟨1, 0⟩ ∧ rt2lt ⟨1, 0⟩ ⟨3, 2⟩ ∧
    gMid2 ⟨-1, 1⟩ = ⟨6, 0⟩ ∧ rt2lt ⟨2, 0⟩ ⟨6, 0⟩ := by
  decide

theorem cross_identity (x y z w : Int) :
    (x + y) * (z + w) + (x - y) * (z - w) = 2 * (x * z + y * w) := by
  have h1 : (x + y) * (z + w) = x * z + x * w + y * z + y * w := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (x - y) * (z - w) = x * z - x * w - y * z + y * w := by
    have hx : x - y = x + -y := Int.sub_eq_add_neg
    have hz : z - w = z + -w := Int.sub_eq_add_neg
    rw [hx, hz, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

/-- S5. The quadratic readout conserves the comparison total on all pair scalars
(componentwise: DER-62's two-point identity and the cross identity). -/
theorem quadratic_readout_conserves (x y : Rt2) :
    rt2add (gQuad (rt2add x y)) (gQuad (rt2sub x y)) =
      rt2double (rt2add (gQuad x) (gQuad y)) := by
  cases x with
  | mk p q =>
    cases y with
    | mk r s =>
      simp only [gQuad, rt2mul, rt2add, rt2sub, rt2double, Rt2.mk.injEq]
      have h1 := WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity p r
      have h2 := WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity q s
      have h3 := cross_identity p r q s
      have h4 := cross_identity q s p r
      constructor
      · omega
      · omega

/-- S5, S7. The quadratic readout is `√2`-homogeneous. -/
theorem quadratic_readout_sqrt2_homogeneous (x : Rt2) :
    gQuad (rt2mul sqrt2 x) = rt2double (gQuad x) := by
  rw [sqrt2_times]
  cases x with
  | mk p q =>
    simp only [gQuad, rt2mul, rt2double, Rt2.mk.injEq]
    constructor
    · rw [four_sq q]
      omega
    · rw [Int.mul_assoc 2 q p, Int.mul_comm p (2 * q), Int.mul_assoc 2 q p]
      have hc : p * q = q * p := Int.mul_comm p q
      omega

theorem quadratic_readout_conserves_normalized (x y : Rt2) :
    rt2add (gQuad (cmpPlus x y)) (gQuad (cmpMinus x y)) =
      rt2double (rt2double (rt2add (gQuad x) (gQuad y))) := by
  unfold cmpPlus cmpMinus
  rw [quadratic_readout_sqrt2_homogeneous, quadratic_readout_sqrt2_homogeneous,
    rt2double_add, quadratic_readout_conserves]

/-- The `√2`-homogeneity clause for a readout on pair scalars (row 4.3, S7). -/
def Sqrt2Homogeneous (g : Rt2 → Rt2) : Prop := ∀ x, g (rt2mul sqrt2 x) = rt2double (g x)

theorem quadratic_readout_is_sqrt2_homogeneous : Sqrt2Homogeneous gQuad :=
  quadratic_readout_sqrt2_homogeneous

def grid : List Int := [-2, -1, 0, 1, 2]

def conservesOn (g : Rt2 → Rt2) (x y : Rt2) : Bool :=
  decide (rt2add (g (cmpPlus x y)) (g (cmpMinus x y)) =
    rt2double (rt2double (rt2add (g x) (g y))))

/-- S5. The 625-pair grid: the quadratic, conjugate, and midpoint readouts all conserve
the comparison total. -/
theorem conservation_on_grid :
    (grid.all fun p => grid.all fun q => grid.all fun r => grid.all fun s =>
      conservesOn gQuad ⟨p, q⟩ ⟨r, s⟩ && conservesOn gConj ⟨p, q⟩ ⟨r, s⟩ &&
        conservesOn gMid2 ⟨p, q⟩ ⟨r, s⟩) = true := by
  decide

theorem conjugate_sqrt2_homogeneous_on_grid :
    (grid.all fun p => grid.all fun q =>
      decide (gConj (rt2mul sqrt2 ⟨p, q⟩) = rt2double (gConj ⟨p, q⟩))) = true := by
  decide

/-! ### S5: the conjugate rule is multiplicative; the midpoint mixture is not

The two obstructions are separate. The conjugate rule `gConj x = σ(x)²` preserves
multiplication (conjugation is a ring map), so multiplicativity alone cannot
eliminate it; it is eliminated by reversing the declared order
(`conjugate_reverses_order` above). The midpoint mixture fails multiplicativity. -/

theorem rt2mul_comm (x y : Rt2) : rt2mul x y = rt2mul y x := by
  cases x
  cases y
  simp only [rt2mul, Rt2.mk.injEq, Int.mul_comm]
  constructor <;> first | trivial | omega

theorem rt2conj_mul (x y : Rt2) : rt2conj (rt2mul x y) = rt2mul (rt2conj x) (rt2conj y) := by
  cases x
  cases y
  simp only [rt2mul, rt2conj, Rt2.mk.injEq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  constructor <;> first | trivial | omega

theorem rt2mul_assoc (x y z : Rt2) : rt2mul (rt2mul x y) z = rt2mul x (rt2mul y z) := by
  cases x
  cases y
  cases z
  simp only [rt2mul, Rt2.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  constructor <;> first | trivial | omega

/-- S5. The conjugate readout is multiplicative on every pair scalar. -/
theorem gConj_mul (x y : Rt2) : gConj (rt2mul x y) = rt2mul (gConj x) (gConj y) := by
  unfold gConj
  rw [rt2conj_mul]
  -- (cx·cy)(cx·cy) = (cx·cx)(cy·cy)
  rw [rt2mul_assoc, ← rt2mul_assoc (rt2conj y), rt2mul_comm (rt2conj y) (rt2conj x),
    rt2mul_assoc, ← rt2mul_assoc]

/-- S5. The midpoint mixture is not multiplicative: `gMid2` is twice the midpoint, so
multiplicativity of the midpoint reads `gMid2 (x y) · 2 = gMid2 x · gMid2 y`, which fails
at `x = y = 1 + √2` (`(1 + √2)² = 3 + 2√2`). -/
theorem gMid_not_multiplicative :
    rt2mul ⟨1, 1⟩ ⟨1, 1⟩ = ⟨3, 2⟩ ∧
      rt2double (gMid2 (rt2mul ⟨1, 1⟩ ⟨1, 1⟩)) ≠ rt2mul (gMid2 ⟨1, 1⟩) (gMid2 ⟨1, 1⟩) := by
  decide

/-! ## S8: one mechanism -/

/-- The two-sector quadratic capacity. -/
def quadCapacity (u : Staging Bool) : Int := u false * u false + u true * u true

/-- S8. The quadratic capacity satisfies the law: it is DER-62's two-point identity
on each sector. -/
theorem quadCapacity_conserves : CapacityConservation quadCapacity := by
  intro u v
  have hx :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u false) (v false)
  have hy :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u true) (v true)
  show (u false + v false) * (u false + v false) + (u true + v true) * (u true + v true) +
      ((u false - v false) * (u false - v false) + (u true - v true) * (u true - v true)) =
    2 * (u false * u false + u true * u true + (v false * v false + v true * v true))
  omega

theorem quadCapacity_nonneg : Nonneg quadCapacity := fun u =>
  Int.add_nonneg (int_sq_nonneg (u false)) (int_sq_nonneg (u true))

theorem quadCapacity_reciprocity : Reciprocity quadCapacity :=
  reciprocity_of_law quadCapacity_conserves quadCapacity_nonneg

/-- S8. The counting capacity of the two-sector account fails the law. -/
theorem countCapacity_violates_law : ¬ CapacityConservation countCapacity := by
  intro h
  exact absurd (h e1 e2) (by decide)

theorem polarization_identity (p q : Int) :
    (p + q) * (p + q) - (p + -q) * (p + -q) = 4 * (p * q) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (p + -q) * (p + -q) = p * p - p * q - q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_mul, Int.neg_neg]
    omega
  have h3 : q * p = p * q := Int.mul_comm q p
  omega

theorem sum_sq_identity (p q : Int) :
    (p + q) * (p + q) + (p + -q) * (p + -q) = 2 * (p * p + q * q) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (p + -q) * (p + -q) = p * p - p * q - q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_mul, Int.neg_neg]
    omega
  omega

open WitnessedDifference.AdditiveTensorCompletion WitnessedDifference.DaggerObserverPairing in
/-- S8. DER-61's pairing is the polarization of its own self-pairing. -/
theorem gram_pairing_is_polarization {X : Type} (L : Observation X) (a b : Signed X) :
    4 * observerPairing L a b =
      observerPairing L (signedAdd a b) (signedAdd a b) -
        observerPairing L (signedSub a b) (signedSub a b) := by
  unfold observerPairing signedSub
  rw [L.map_add, L.map_add, L.map_neg]
  cases hp : L.toFun a with
  | mk p1 p2 =>
    cases hq : L.toFun b with
    | mk q1 q2 =>
      simp only [dot, vecAdd, vecNeg]
      have h1 := polarization_identity p1 q1
      have h2 := polarization_identity p2 q2
      omega

open WitnessedDifference.AdditiveTensorCompletion WitnessedDifference.DaggerObserverPairing in
/-- S8. DER-61's self-pairing satisfies the law. -/
theorem gram_capacity_conserves {X : Type} (L : Observation X) (a b : Signed X) :
    observerPairing L (signedAdd a b) (signedAdd a b) +
        observerPairing L (signedSub a b) (signedSub a b) =
      2 * (observerPairing L a a + observerPairing L b b) := by
  unfold observerPairing signedSub
  rw [L.map_add, L.map_add, L.map_neg]
  cases hp : L.toFun a with
  | mk p1 p2 =>
    cases hq : L.toFun b with
    | mk q1 q2 =>
      simp only [dot, vecAdd, vecNeg]
      have h1 := sum_sq_identity p1 q1
      have h2 := sum_sq_identity p2 q2
      omega

/-- S8. No integer scalar squares to 2 (DER-62's 2-adic obstruction, imported). -/
theorem no_integer_scalar_squares_to_two : ¬ ∃ s : Int, s * s = 2 := by
  rintro ⟨s, hs⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    omega
  have h := WitnessedDifference.GaussianIntQuantumReadout.int_two_mul_sq_ne_sq 1 s hs0
  apply h
  rw [hs]
  decide

/-- S8. No integer scalar brings the shared part of `e1, e2` to unit capacity. -/
theorem shared_part_has_no_integer_normalizer : ¬ ∃ s : Int, s * s * 2 = 1 := by
  rintro ⟨s, hs⟩
  omega

/-- S8. What the law yields without continuity: the polarized pairing with symmetry,
additivity, integer homogeneity, and the self-pairing identity. This is the pairing
IMG-03 asks for; what IMG-03 lacks is the law itself, which the counting capacity
fails (`countCapacity_violates_law`). -/
theorem pairing_from_law {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap) :
    (∀ u v, pol cap u v = pol cap v u) ∧
    (∀ x y z, pol cap (vadd x y) z = pol cap x z + pol cap y z) ∧
    (∀ (t : Int) x z, pol cap (vsmul t x) z = t * pol cap x z) ∧
    (∀ u, pol cap u u = 4 * cap u) :=
  ⟨pol_symm hL, pol_add_left hL, pol_smul_left hL, pol_self hL⟩

/-! ## Negative boundaries: finite forms -/

/-- B1. The third-order sum of the counting cost vanishes on nonnegative stagings; the
same cost reaches the readout sum 4 (`pr_account_reaches_four`). -/
theorem counting_third_order_sum_zero (u v w : Staging Bool)
    (hu : NonnegPair u) (hv : NonnegPair v) (hw : NonnegPair w) :
    countCost (vadd (vadd u v) w) - countCost (vadd u v) - countCost (vadd u w) -
        countCost (vadd v w) + countCost u + countCost v + countCost w = 0 := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := hw
  have hf := iabs_third_order_sum_zero (u false) (v false) (w false) hu1 hv1 hw1
  have ht := iabs_third_order_sum_zero (u true) (v true) (w true) hu2 hv2 hw2
  show iabs (u false + v false + w false) + iabs (u true + v true + w true) -
      (iabs (u false + v false) + iabs (u true + v true)) -
      (iabs (u false + w false) + iabs (u true + w true)) -
      (iabs (v false + w false) + iabs (v true + w true)) +
      (iabs (u false) + iabs (u true)) + (iabs (v false) + iabs (v true)) +
      (iabs (w false) + iabs (w true)) = 0
  omega

/-- B2. An indefinite capacity that satisfies the law. -/
def indefiniteCapacity (u : Staging Bool) : Int :=
  u false * u false + 4 * (u false * u true) + u true * u true

theorem indefinite_capacity_conserves : CapacityConservation indefiniteCapacity := by
  intro u v
  have h1 :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u false) (v false)
  have h2 :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u true) (v true)
  have h3 := cross_identity (u false) (v false) (u true) (v true)
  show (u false + v false) * (u false + v false) + 4 * ((u false + v false) * (u true + v true)) +
        (u true + v true) * (u true + v true) +
      ((u false - v false) * (u false - v false) + 4 * ((u false - v false) * (u true - v true)) +
        (u true - v true) * (u true - v true)) =
    2 * (u false * u false + 4 * (u false * u true) + u true * u true +
      (v false * v false + 4 * (v false * v true) + v true * v true))
  omega

/-- B2. Nonnegativity on `e1`, `e2`, `e1 + e2` does not give a positive pairing: the
capacity of `e1 − e2` is `−2`. -/
theorem weak_positivity_does_not_give_pairing :
    0 ≤ indefiniteCapacity e1 ∧ 0 ≤ indefiniteCapacity e2 ∧
    0 ≤ indefiniteCapacity (vadd e1 e2) ∧ indefiniteCapacity (vsub e1 e2) < 0 := by
  decide

/-- B3. No cost-preserving symmetry of the counting account sends `e1` to `(1, 1)`. -/
theorem no_counting_symmetry_mixes_sectors :
    ¬ ∃ T : Staging Bool → Staging Bool,
      (∀ u v, T (vadd u v) = vadd (T u) (T v)) ∧ (∀ u, T (vneg u) = vneg (T u)) ∧
      (∀ u, countCost (T u) = countCost u) ∧ T e1 = fplus := by
  rintro ⟨T, _, _, hc, hT⟩
  have h := hc e1
  rw [hT] at h
  exact absurd h (by decide)

/-! ### The rational CHSH example through the scaled law

Capacity `x² + y²`, probes `f = (7/10)(x + y)`, `g = (7/10)(x − y)`, denominator
`d = 10`: numerators `7(x + y)`, `7(x − y)` over `d`, capacity numerator `100 (x² + y²)`
over `d²`. On the coordinate unit vectors the bit numerator is `392 ≤ 400` and
`S_num = 28` with `784 ≤ 800`, while `784 > 4 · 100`: `S = 14/5 > 2`. The integer
specialization `chsh_sq_le_eight_of_law` cannot instantiate this example; the scaled
law does. -/

def ratCap (u : Staging Bool) : Int := 100 * quadCapacity u
def ratF (u : Staging Bool) : Int := 7 * (u false + u true)
def ratG (u : Staging Bool) : Int := 7 * (u false - u true)

theorem ratCap_conserves : CapacityConservation ratCap := by
  intro u v
  have h := quadCapacity_conserves u v
  unfold ratCap
  omega

theorem sq_scale (k t : Int) : (k * t) * (k * t) = (k * k) * (t * t) := by
  rw [Int.mul_assoc, Int.mul_left_comm t k t, ← Int.mul_assoc]

theorem ratProbe_bound (s : Int) (a b : Int) (hs : s * s ≤ 2 * (a * a + b * b)) :
    (7 * s) * (7 * s) ≤ 100 * (a * a + b * b) := by
  rw [sq_scale]
  have ha := int_sq_nonneg a
  have hb := int_sq_nonneg b
  omega

theorem ratF_bound (w : Staging Bool) : ratF w * ratF w ≤ ratCap w :=
  ratProbe_bound _ _ _ (sq_sum_le_twice (w false) (w true))

theorem ratG_bound (w : Staging Bool) : ratG w * ratG w ≤ ratCap w := by
  have h := sq_sum_le_twice (w false) (-(w true))
  have hn : (-(w true)) * (-(w true)) = w true * w true := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [hn, ← Int.sub_eq_add_neg] at h
  exact ratProbe_bound _ _ _ h

/-- The rational example satisfies every hypothesis of the scaled law at `d = 10`,
reaches `S_num = 28`, and exceeds the classical `|S| ≤ 2` (`28² > 4 · 10²`). -/
theorem rational_chsh_example_scaled :
    (ratF e1 + ratG e1 + ratF e2 - ratG e2) * (ratF e1 + ratG e1 + ratF e2 - ratG e2) ≤
      8 * (10 * 10) ∧
    (ratF e1, ratG e1, ratF e2, ratG e2) = (7, 7, 7, -7) ∧
    (ratF e1 + ratF e2) * (ratF e1 + ratF e2) + (ratG e1 - ratG e2) * (ratG e1 - ratG e2) = 392 ∧
    (28 * 28 : Int) = 784 ∧ (4 * (10 * 10) : Int) < 784 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  exact chsh_sq_le_eight_scaled_of_law ratCap_conserves ratF ratG
    (fun u v => by simp only [ratF, vadd]; omega) (fun u v => by simp only [ratG, vsub]; omega)
    ratF_bound ratG_bound 10 e1 e2 (by decide) (by decide)

end OmegaCodex.Bridge
