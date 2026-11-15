import dag.derivations.«09_information».f2_dyadic_schedules.DyadicSchedules
import dag.derivations.«09_information».f2_minimum_polynomial.MinimumPolynomial

/-!
# Quantitative LinearControl algebra, F2 score bounds, and Horner polynomial controls

Connects the supporting quantitative FTC (`FundamentalCalculus`, `DyadicSchedules`)
to the actual F2 activation score `S(x) = C(x)(1 - D(x))` and to arbitrary Horner
polynomials (`MinimumPolynomial`, `DER-9133`).

All product and score remainder bounds take explicit visible `BoundedBy` hypotheses
on `[0,1]`; no hidden compactness or continuous-maximum theorem is assumed.
-/
namespace F2ScoreBounds
open Lean.Grind Std Preorder OrderedAdd
open WitnessedDifference.LocalCalculus
open WitnessedDifference.ConstructiveOrderedField
open WitnessedDifference.DyadicPresentation
open F2IntervalDomain F2FundamentalCalculus F2DyadicSchedules F2MinimumPolynomial

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
set_option autoImplicit false
attribute [local instance] Semiring.natCast Ring.intCast

local instance {S : Type u} [CommRing S] : Std.Associative (α := S) (· + ·) := ⟨Semiring.add_assoc⟩
local instance {S : Type u} [CommRing S] : Std.Commutative (α := S) (· + ·) := ⟨Semiring.add_comm⟩
local instance {S : Type u} [CommRing S] : Std.Associative (α := S) (· * ·) := ⟨Semiring.mul_assoc⟩
local instance {S : Type u} [CommRing S] : Std.Commutative (α := S) (· * ·) := ⟨CommRing.mul_comm⟩

local notation "Point" => UnitPoint R

/-! ### Modulus algebra -/

def addModulus (w v : Modulus R) : Modulus R where
  value t := w.value t + v.value t
  nonneg t ht := by
    simpa only [AddCommMonoid.zero_add] using add_le_add (w.nonneg t ht) (v.nonneg t ht)
  mono s t hs hst := add_le_add (w.mono s t hs hst) (v.mono s t hs hst)
  small e he := by
    obtain ⟨dw, hdw, hww⟩ := w.small (half e) (half_pos he)
    obtain ⟨dv, hdv, hwv⟩ := v.small (half e) (half_pos he)
    refine ⟨meet dw dv, meet_pos hdw hdv, fun t ht htm => ?_⟩
    have h1 := hww t ht (Preorder.lt_of_lt_of_le htm (meet_le_left dw dv))
    have h2 := hwv t ht (Preorder.lt_of_lt_of_le htm (meet_le_right dw dv))
    have hsum := add_lt_add h1 h2
    simpa only [half_add] using hsum

theorem addModulus_value (w v : Modulus R) (t : R) :
    (addModulus w v).value t = w.value t + v.value t := rfl

def scaleModulus (c : R) (hc : 0 ≤ c) (w : Modulus R) : Modulus R where
  value t := c * w.value t
  nonneg t ht := WitnessedDifference.ConstructiveOrderedField.mul_nonneg hc (w.nonneg t ht)
  mono s t hs hst := mul_le_left (w.mono s t hs hst) hc
  small e he := by
    by_cases hc0 : c = 0
    · refine ⟨1, OrderedRing.zero_lt_one, fun t _ _ => ?_⟩
      rw [hc0, Semiring.zero_mul]
      exact he
    · have hcp : 0 < c :=
        WitnessedDifference.ConstructiveOrderedField.lt_of_le_of_ne hc (Ne.symm hc0)
      obtain ⟨d, hd, hw⟩ := w.small (e / c) (positive_div he hcp)
      refine ⟨d, hd, fun t ht htd => ?_⟩
      have hwt := hw t ht htd
      have hm := OrderedRing.mul_lt_mul_of_pos_left hwt hcp
      have hcancel : c * (e / c) = e := by
        rw [CommRing.mul_comm c (e / c), Field.div_mul_cancel hc0]
      rw [hcancel] at hm
      exact hm

theorem scaleModulus_value (c : R) (hc : 0 ≤ c) (w : Modulus R) (t : R) :
    (scaleModulus c hc w).value t = c * w.value t := rfl

def lipschitzModulus (L : R) (hL : 0 ≤ L) : Modulus R :=
  scaleModulus L hL identityModulus

theorem lipschitzModulus_value (L : R) (hL : 0 ≤ L) (t : R) :
    (lipschitzModulus L hL).value t = L * t := rfl

/-! ### Explicit visible interval bounds on [0,1] (no hidden compactness) -/

def BoundedBy (f : Point → R) (B : R) : Prop :=
  ∀ x : Point, mag (f x) ≤ B

theorem boundedBy_nonneg {f : Point → R} {B : R} (hf : BoundedBy f B) : 0 ≤ B :=
  le_trans (mag_nonneg (f zeroPoint)) (hf zeroPoint)

theorem boundedBy_mono {f : Point → R} {B B' : R} (hf : BoundedBy f B) (hle : B ≤ B') :
    BoundedBy f B' :=
  fun x => le_trans (hf x) hle

theorem boundedBy_const (c : R) : BoundedBy (fun _ : Point => c) (mag c) :=
  fun _ => le_refl _

theorem boundedBy_zero : BoundedBy (fun _ : Point => (0 : R)) 0 := by
  intro _
  rw [mag_zero]
  exact le_refl _

theorem boundedBy_one : BoundedBy (fun _ : Point => (1 : R)) 1 := by
  intro _
  rw [mag_of_nonneg (Preorder.le_of_lt OrderedRing.zero_lt_one)]
  exact le_refl _

theorem unitPoint_mag_le_one (x : Point) : mag x.val ≤ 1 := by
  rw [mag_of_nonneg x.property.1]
  exact x.property.2

theorem boundedBy_val : BoundedBy (fun x : Point => x.val) 1 :=
  unitPoint_mag_le_one

theorem boundedBy_neg {f : Point → R} {B : R} (hf : BoundedBy f B) :
    BoundedBy (fun x => -f x) B := by
  intro x
  rw [mag_neg]
  exact hf x

theorem boundedBy_add {f g : Point → R} {Bf Bg : R}
    (hf : BoundedBy f Bf) (hg : BoundedBy g Bg) :
    BoundedBy (fun x => f x + g x) (Bf + Bg) :=
  fun x => le_trans (mag_add (f x) (g x)) (add_le_add (hf x) (hg x))

theorem boundedBy_sub {f g : Point → R} {Bf Bg : R}
    (hf : BoundedBy f Bf) (hg : BoundedBy g Bg) :
    BoundedBy (fun x => f x - g x) (Bf + Bg) := by
  intro x
  change mag (f x - g x) ≤ Bf + Bg
  rw [Ring.sub_eq_add_neg]
  exact le_trans (mag_add (f x) (-g x)) (add_le_add (hf x) (by rw [mag_neg]; exact hg x))

theorem boundedBy_scale (c : R) {f : Point → R} {B : R} (hf : BoundedBy f B) :
    BoundedBy (fun x => c * f x) (mag c * B) := by
  intro x
  rw [mag_mul]
  exact mul_le_left (hf x) (mag_nonneg c)

theorem boundedBy_mul {f g : Point → R} {Bf Bg : R}
    (hf : BoundedBy f Bf) (hg : BoundedBy g Bg) :
    BoundedBy (fun x => f x * g x) (Bf * Bg) := by
  intro x
  rw [mag_mul]
  exact le_trans
    (mul_le_right (hf x) (mag_nonneg (g x)))
    (mul_le_left (hg x) (boundedBy_nonneg hf))

theorem boundedBy_one_sub {D : Point → R} {BD : R} (hD : BoundedBy D BD) :
    BoundedBy (fun x => 1 - D x) (1 + BD) :=
  boundedBy_sub boundedBy_one hD

theorem boundedBy_one_sub_unit {D : Point → R}
    (hD0 : ∀ x : Point, 0 ≤ D x) (hD1 : ∀ x : Point, D x ≤ 1) :
    BoundedBy (fun x => 1 - D x) 1 := by
  intro x
  have hnn : 0 ≤ 1 - D x := sub_nonneg_iff.mpr (hD1 x)
  rw [mag_of_nonneg hnn]
  have hle : 1 - D x ≤ 1 - 0 := sub_mono (le_refl 1) (hD0 x)
  simpa only [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero] using hle

theorem unit_step_mag_le_one (x y : Point) : mag (y.val - x.val) ≤ 1 := by
  apply mag_le (width_le_one x y)
  rw [AddCommGroup.neg_sub]
  exact width_le_one y x

/-! ### Remainder identities and LinearControl closure -/

theorem const_remainder (c : R) (x y : Point) :
    remainder (fun _ : Point => c) (fun _ => 0) x y = 0 := by
  simpa only [Semiring.zero_mul, AddCommMonoid.zero_add] using affine_remainder (0 : R) c x y

theorem const_control (c : R) :
    LinearControl (fun _ : Point => c) (fun _ => 0) zeroModulus := by
  simpa only [Semiring.zero_mul, AddCommMonoid.zero_add] using affine_control (0 : R) c

theorem val_remainder (x y : Point) :
    remainder (fun t : Point => t.val) (fun _ => 1) x y = 0 := by
  simpa only [Semiring.one_mul, AddCommMonoid.add_zero] using affine_remainder (1 : R) 0 x y

theorem val_control :
    LinearControl (fun t : Point => t.val) (fun _ => 1) zeroModulus := by
  simpa only [Semiring.one_mul, AddCommMonoid.add_zero] using affine_control (1 : R) 0

theorem control_congr {F F' g g' : Point → R} {w : Modulus R}
    (hF : ∀ x, F x = F' x) (hg : ∀ x, g x = g' x)
    (hc : LinearControl F g w) : LinearControl F' g' w := by
  intro x y
  have hr : remainder F' g' x y = remainder F g x y := by
    simp only [remainder, increment, linear, hF, hg]
  rw [hr]
  exact hc x y

theorem control_mono_modulus {F g : Point → R} {w v : Modulus R}
    (hc : LinearControl F g w) (hle : ∀ t, 0 ≤ t → w.value t ≤ v.value t) :
    LinearControl F g v := by
  intro x y
  have ht := mag_nonneg (y.val - x.val)
  exact le_trans (hc x y) (mul_le_left (hle _ ht) ht)

theorem remainder_add (F G g h : Point → R) (x y : Point) :
    remainder (fun t => F t + G t) (fun t => g t + h t) x y =
      remainder F g x y + remainder G h x y := by
  simp only [remainder, increment, linear, Ring.sub_eq_add_neg,
    Semiring.right_distrib, AddCommGroup.neg_add]
  ac_rfl

theorem remainder_neg (F g : Point → R) (x y : Point) :
    remainder (fun t => -F t) (fun t => -g t) x y = -remainder F g x y := by
  simp only [remainder, increment, linear, Ring.sub_eq_add_neg,
    Ring.neg_mul, AddCommGroup.neg_add, AddCommGroup.neg_neg]

theorem remainder_scale (c : R) (F g : Point → R) (x y : Point) :
    remainder (fun t => c * F t) (fun t => c * g t) x y = c * remainder F g x y := by
  unfold remainder increment linear
  rw [← mul_sub c (F y) (F x), Semiring.mul_assoc c (g x) (y.val - x.val), ← mul_sub]

theorem one_sub_increment (D : Point → R) (x y : Point) :
    (1 - D y) - (1 - D x) = -(D y - D x) := by
  rw [Ring.sub_eq_add_neg 1 (D y), Ring.sub_eq_add_neg 1 (D x),
    shared_left_sub (-D y) (-D x) 1]
  simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]

theorem one_sub_remainder (D h : Point → R) (x y : Point) :
    remainder (fun t => 1 - D t) (fun t => -h t) x y = -remainder D h x y := by
  unfold remainder increment linear
  rw [one_sub_increment D x y, Ring.neg_mul]
  simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]

theorem control_add {F G g h : Point → R} {w v : Modulus R}
    (hF : LinearControl F g w) (hG : LinearControl G h v) :
    LinearControl (fun t => F t + G t) (fun t => g t + h t) (addModulus w v) := by
  intro x y
  rw [remainder_add, addModulus_value, Semiring.left_distrib]
  exact le_trans (mag_add _ _) (add_le_add (hF x y) (hG x y))

theorem control_neg {F g : Point → R} {w : Modulus R}
    (hF : LinearControl F g w) :
    LinearControl (fun t => -F t) (fun t => -g t) w := by
  intro x y
  rw [remainder_neg, mag_neg]
  exact hF x y

theorem control_sub {F G g h : Point → R} {w v : Modulus R}
    (hF : LinearControl F g w) (hG : LinearControl G h v) :
    LinearControl (fun t => F t - G t) (fun t => g t - h t) (addModulus w v) := by
  intro x y
  rw [remainder_sub, Ring.sub_eq_add_neg (remainder F g x y), addModulus_value, Semiring.left_distrib]
  exact le_trans (mag_add _ _) (add_le_add (hF x y) (by rw [mag_neg]; exact hG x y))

theorem control_scale (c : R) {F g : Point → R} {w : Modulus R}
    (hF : LinearControl F g w) :
    LinearControl (fun t => c * F t) (fun t => c * g t) (scaleModulus (mag c) (mag_nonneg c) w) := by
  intro x y
  rw [remainder_scale, mag_mul, scaleModulus_value]
  have h1 := mul_le_left (hF x y) (mag_nonneg c)
  have heq : mag c * (mag (y.val - x.val) * w.value (mag (y.val - x.val))) =
      mag (y.val - x.val) * (mag c * w.value (mag (y.val - x.val))) := by ac_rfl
  rw [← heq]
  exact h1

theorem one_sub_control {D h : Point → R} {v : Modulus R}
    (hD : LinearControl D h v) :
    LinearControl (fun t => 1 - D t) (fun t => -h t) v := by
  intro x y
  rw [one_sub_remainder, mag_neg]
  exact hD x y

def lipConst (Bg : R) (w : Modulus R) : R := Bg + w.value 1

theorem lipConst_nonneg {g : Point → R} {Bg : R} (hg : BoundedBy g Bg) (w : Modulus R) :
    0 ≤ lipConst Bg w := by
  unfold lipConst
  have hBg := boundedBy_nonneg hg
  have hw1 := w.nonneg 1 (Preorder.le_of_lt OrderedRing.zero_lt_one)
  simpa only [AddCommMonoid.zero_add] using add_le_add hBg hw1

theorem increment_bound_of_control {F g : Point → R} {Bg : R} {w : Modulus R}
    (hF : LinearControl F g w) (hg : BoundedBy g Bg) (x y : Point) :
    mag (increment F x y) ≤ lipConst Bg w * mag (y.val - x.val) := by
  have hsplit : increment F x y = linear g x y + remainder F g x y := by
    unfold remainder
    rw [Semiring.add_comm, AddCommGroup.sub_add_cancel]
  rw [hsplit]
  have ht0 := mag_nonneg (y.val - x.val)
  have ht1 := unit_step_mag_le_one x y
  have hlin : mag (linear g x y) ≤ Bg * mag (y.val - x.val) := by
    unfold linear
    rw [mag_mul]
    exact mul_le_right (hg x) ht0
  have hrem : mag (remainder F g x y) ≤ w.value 1 * mag (y.val - x.val) := by
    have hr := hF x y
    have hw := mul_le_left (w.mono _ 1 ht0 ht1) ht0
    rw [CommRing.mul_comm (mag (y.val - x.val)) (w.value 1)] at hw
    exact le_trans hr hw
  have hsum := le_trans (mag_add _ _) (add_le_add hlin hrem)
  unfold lipConst
  simpa only [Semiring.right_distrib] using hsum

theorem linear_three_sub {S : Type u} [CommRing S] (p q r lg lh : S) :
    (p + q + r) - (lg + lh) = (q - lg) + (r - lh) + p := by
  simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add]
  ac_rfl

theorem remainder_mul (F G g h : Point → R) (x y : Point) :
    remainder (fun t => F t * G t) (fun t => g t * G t + F t * h t) x y =
      remainder F g x y * G x + F x * remainder G h x y +
      increment F x y * increment G x y := by
  unfold remainder increment linear
  rw [← product_error (F y) (F x) (G y) (G x), CommRing.mul_comm (G y - G x) (F x)]
  have hl : (g x * G x + F x * h x) * (y.val - x.val) =
      (g x * (y.val - x.val)) * G x + F x * (h x * (y.val - x.val)) := by
    rw [Semiring.right_distrib]
    ac_rfl
  rw [hl, linear_three_sub, ← sub_mul, ← mul_sub]

def productModulus {F G g h : Point → R} {BF BG Bg Bh : R}
    (hBF : BoundedBy F BF) (hBG : BoundedBy G BG)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    (w v : Modulus R) : Modulus R :=
  addModulus
    (addModulus
      (scaleModulus BG (boundedBy_nonneg hBG) w)
      (scaleModulus BF (boundedBy_nonneg hBF) v))
    (lipschitzModulus
      (lipConst Bg w * lipConst Bh v)
      (WitnessedDifference.ConstructiveOrderedField.mul_nonneg
        (lipConst_nonneg hBg w) (lipConst_nonneg hBh v)))

theorem productModulus_value {F G g h : Point → R} {BF BG Bg Bh : R}
    (hBF : BoundedBy F BF) (hBG : BoundedBy G BG)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    (w v : Modulus R) (t : R) :
    (productModulus hBF hBG hBg hBh w v).value t =
      (BG * w.value t + BF * v.value t) + (lipConst Bg w * lipConst Bh v) * t := rfl

theorem control_mul {F G g h : Point → R} {BF BG Bg Bh : R} {w v : Modulus R}
    (hF : LinearControl F g w) (hG : LinearControl G h v)
    (hBF : BoundedBy F BF) (hBG : BoundedBy G BG)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh) :
    LinearControl (fun t => F t * G t) (fun t => g t * G t + F t * h t)
      (productModulus hBF hBG hBg hBh w v) := by
  intro x y
  let t := mag (y.val - x.val)
  have ht0 : 0 ≤ t := mag_nonneg (y.val - x.val)
  rw [remainder_mul]
  have h123 : mag (remainder F g x y * G x + F x * remainder G h x y +
      increment F x y * increment G x y) ≤
      (mag (remainder F g x y * G x) + mag (F x * remainder G h x y)) +
      mag (increment F x y * increment G x y) :=
    le_trans (mag_add _ _) (add_le_add (mag_add _ _) (le_refl _))
  have hb1 : mag (remainder F g x y * G x) ≤ t * (BG * w.value t) := by
    rw [mag_mul]
    have ha := mul_le_right (hF x y) (mag_nonneg (G x))
    have hb := mul_le_left (hBG x)
      (WitnessedDifference.ConstructiveOrderedField.mul_nonneg ht0 (w.nonneg t ht0))
    have hc := le_trans ha hb
    have heq : (t * w.value t) * BG = t * (BG * w.value t) := by ac_rfl
    rw [← heq]
    exact hc
  have hb2 : mag (F x * remainder G h x y) ≤ t * (BF * v.value t) := by
    rw [mag_mul]
    have ha := mul_le_right (hBF x) (mag_nonneg (remainder G h x y))
    have hb := mul_le_left (hG x y) (boundedBy_nonneg hBF)
    have hc := le_trans ha hb
    have heq : BF * (t * v.value t) = t * (BF * v.value t) := by ac_rfl
    rw [← heq]
    exact hc
  have hb3 : mag (increment F x y * increment G x y) ≤
      t * ((lipConst Bg w * lipConst Bh v) * t) := by
    rw [mag_mul]
    have hiF := increment_bound_of_control hF hBg x y
    have hiG := increment_bound_of_control hG hBh x y
    have ha := mul_le_right hiF (mag_nonneg (increment G x y))
    have hb := mul_le_left hiG
      (WitnessedDifference.ConstructiveOrderedField.mul_nonneg (lipConst_nonneg hBg w) ht0)
    have hc := le_trans ha hb
    have heq : (lipConst Bg w * t) * (lipConst Bh v * t) =
        t * ((lipConst Bg w * lipConst Bh v) * t) := by ac_rfl
    rw [← heq]
    exact hc
  have htot := le_trans h123 (add_le_add (add_le_add hb1 hb2) hb3)
  rw [productModulus_value]
  have hrhs : (t * (BG * w.value t) + t * (BF * v.value t)) +
      t * ((lipConst Bg w * lipConst Bh v) * t) =
      t * ((BG * w.value t + BF * v.value t) + (lipConst Bg w * lipConst Bh v) * t) := by
    simp only [Semiring.left_distrib]
  rw [← hrhs]
  exact htot

/-! ### Quantitative LinearControl and FTC bounds for the F2 activation score S = C(1 - D) -/

def scoreSlope (C D g h : Point → R) (x : Point) : R :=
  g x * (1 - D x) - C x * h x

theorem scoreSlope_eq_mul (C D g h : Point → R) (x : Point) :
    g x * (1 - D x) + C x * (-h x) = scoreSlope C D g h x := by
  unfold scoreSlope
  rw [Ring.mul_neg, ← Ring.sub_eq_add_neg]

theorem score_remainder (C D g h : Point → R) (x y : Point) :
    remainder (score C D) (scoreSlope C D g h) x y =
      remainder C g x y * (1 - D x) - C x * remainder D h x y -
      increment C x y * increment D x y := by
  have hslope : (fun t => g t * (1 - D t) + C t * (-h t)) = scoreSlope C D g h := by
    funext t; exact scoreSlope_eq_mul C D g h t
  have hm := remainder_mul C (fun t => 1 - D t) g (fun t => -h t) x y
  rw [hslope] at hm
  change remainder (score C D) (scoreSlope C D g h) x y = _
  unfold score
  rw [hm, one_sub_remainder]
  have hinc : increment (fun t => 1 - D t) x y = -increment D x y :=
    one_sub_increment D x y
  rw [hinc, Ring.mul_neg (C x), Ring.mul_neg (increment C x y)]
  simp only [Ring.sub_eq_add_neg]

def scoreModulus {C D g h : Point → R} {BC BD Bg Bh : R}
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    (w v : Modulus R) : Modulus R :=
  productModulus hBC (boundedBy_one_sub hBD) hBg (boundedBy_neg hBh) w v

theorem scoreModulus_value {C D g h : Point → R} {BC BD Bg Bh : R}
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    (w v : Modulus R) (t : R) :
    (scoreModulus hBC hBD hBg hBh w v).value t =
      ((1 + BD) * w.value t + BC * v.value t) + (lipConst Bg w * lipConst Bh v) * t := rfl

theorem score_control {C D g h : Point → R} {BC BD Bg Bh : R} {w v : Modulus R}
    (hC : LinearControl C g w) (hD : LinearControl D h v)
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh) :
    LinearControl (score C D) (scoreSlope C D g h)
      (scoreModulus hBC hBD hBg hBh w v) :=
  control_congr (fun _ => rfl) (scoreSlope_eq_mul C D g h)
    (control_mul hC (one_sub_control hD) hBC (boundedBy_one_sub hBD) hBg (boundedBy_neg hBh))

def scoreUnitDefectModulus {C D g h : Point → R} {BC Bg Bh : R}
    (hBC : BoundedBy C BC)
    (hD0 : ∀ x : Point, 0 ≤ D x) (hD1 : ∀ x : Point, D x ≤ 1)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    (w v : Modulus R) : Modulus R :=
  productModulus hBC (boundedBy_one_sub_unit hD0 hD1) hBg (boundedBy_neg hBh) w v

theorem scoreUnitDefectModulus_value {C D g h : Point → R} {BC Bg Bh : R}
    (hBC : BoundedBy C BC)
    (hD0 : ∀ x : Point, 0 ≤ D x) (hD1 : ∀ x : Point, D x ≤ 1)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    (w v : Modulus R) (t : R) :
    (scoreUnitDefectModulus hBC hD0 hD1 hBg hBh w v).value t =
      (1 * w.value t + BC * v.value t) + (lipConst Bg w * lipConst Bh v) * t := rfl

theorem score_control_unit_defect {C D g h : Point → R} {BC Bg Bh : R} {w v : Modulus R}
    (hC : LinearControl C g w) (hD : LinearControl D h v)
    (hBC : BoundedBy C BC)
    (hD0 : ∀ x : Point, 0 ≤ D x) (hD1 : ∀ x : Point, D x ≤ 1)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh) :
    LinearControl (score C D) (scoreSlope C D g h)
      (scoreUnitDefectModulus hBC hD0 hD1 hBg hBh w v) :=
  control_congr (fun _ => rfl) (scoreSlope_eq_mul C D g h)
    (control_mul hC (one_sub_control hD)
      hBC (boundedBy_one_sub_unit hD0 hD1) hBg (boundedBy_neg hBh))

theorem score_controlled_unit_deriv {C D g h : Point → R} {BC BD Bg Bh : R} {w v : Modulus R}
    (hC : LinearControl C g w) (hD : LinearControl D h v)
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh) (a : Point) :
    HasUnitDerivAt (score C D) a (scoreSlope C D g h a) :=
  controlled_derivative (score C D) (scoreSlope C D g h) _
    (score_control hC hD hBC hBD hBg hBh) a

theorem unit_interior_max_deriv_zero {f : Point → R} {a : Point} {v : R}
    (ha : 0 < a.val) (ha1 : a.val < 1)
    (hd : HasUnitDerivAt f a v) (hm : UnitMax f a) : v = 0 :=
  interior_max_deriv_zero ha ha1
    (derivative_of_extension (extend_agrees f) ha ha1 hd)
    ((max_iff_extension (extend_agrees f) a).mp hm)

theorem score_controlled_interior_balance {C D g h : Point → R} {BC BD Bg Bh : R} {w v : Modulus R}
    (hC : LinearControl C g w) (hD : LinearControl D h v)
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    {a : Point} (ha : 0 < a.val) (ha1 : a.val < 1) (hm : UnitMax (score C D) a) :
    g a * (1 - D a) = C a * h a := by
  have hd : scoreSlope C D g h a = 0 :=
    unit_interior_max_deriv_zero ha ha1
      (score_controlled_unit_deriv hC hD hBC hBD hBg hBh a) hm
  let lhs := g a * (1 - D a)
  let rhs := C a * h a
  have hsub : lhs - rhs = 0 := hd
  calc
    lhs = (lhs - rhs) + rhs := by
          rw [Ring.sub_eq_add_neg lhs rhs, Semiring.add_assoc, AddCommGroup.neg_add_cancel,
            AddCommMonoid.add_zero]
    _ = rhs := by rw [hsub, AddCommMonoid.zero_add]

theorem score_dyadic_error_bound {C D g h : Point → R} {BC BD Bg Bh : R} {w v : Modulus R}
    (hC : LinearControl C g w) (hD : LinearControl D h v)
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    mag (score C D b - score C D a -
      (dyadicPartition a b hle n).sum (linear (scoreSlope C D g h))) ≤
      (b.val - a.val) *
        (scoreModulus hBC hBD hBg hBh w v).value ((b.val - a.val) / (order n : R)) :=
  dyadic_error_bound (score C D) (scoreSlope C D g h)
    (scoreModulus hBC hBD hBg hBh w v)
    (score_control hC hD hBC hBD hBg hBh) hle n

theorem score_oriented_dyadic_error_bound {C D g h : Point → R} {BC BD Bg Bh : R} {w v : Modulus R}
    (hC : LinearControl C g w) (hD : LinearControl D h v)
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    (x y : Point) (n : Nat) :
    mag (increment (score C D) x y - orientedDyadicSum (scoreSlope C D g h) x y n) ≤
      mag (y.val - x.val) *
        (scoreModulus hBC hBD hBg hBh w v).value (mag (y.val - x.val) / (order n : R)) :=
  oriented_dyadic_error_bound (score C D) (scoreSlope C D g h)
    (scoreModulus hBC hBD hBg hBh w v)
    (score_control hC hD hBC hBD hBg hBh) x y n

theorem score_dyadic_converges (hArch : Archimedean R)
    {C D g h : Point → R} {BC BD Bg Bh : R} {w v : Modulus R}
    (hC : LinearControl C g w) (hD : LinearControl D h v)
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    {a b : Point} (hle : a.val ≤ b.val) :
    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear (scoreSlope C D g h)))
      (score C D b - score C D a) :=
  dyadic_converges_to_increment hArch (score C D) (scoreSlope C D g h)
    (scoreModulus hBC hBD hBg hBh w v)
    (score_control hC hD hBC hBD hBg hBh) hle

theorem score_ftc_accumulation (hArch : Archimedean R) (K : Completion R)
    {C D g h : Point → R} {BC BD Bg Bh : R} {w v : Modulus R}
    (hC : LinearControl C g w) (hD : LinearControl D h v)
    (hBC : BoundedBy C BC) (hBD : BoundedBy D BD)
    (hBg : BoundedBy g Bg) (hBh : BoundedBy h Bh)
    {a b : Point} (hle : a.val ≤ b.val) :
    accumulation K (dyadicSchedule hArch a b hle) (scoreSlope C D g h)
      (doubled (scoreModulus hBC hBD hBg hBh w v))
      (controlled_variation (score C D) (scoreSlope C D g h)
        (scoreModulus hBC hBD hBg hBh w v)
        (score_control hC hD hBC hBD hBg hBh)) =
      score C D b - score C D a :=
  (ftc_local_linear K (dyadicSchedule hArch a b hle)
    (score C D) (scoreSlope C D g h)
    (scoreModulus hBC hBD hBg hBh w v)
    (score_control hC hD hBC hBD hBg hBh)).2

/-! ### Recursive Horner polynomial bounds and controls on [0,1] (reusing DER-9133) -/

def hornerCurve (cs : List R) (x : Point) : R :=
  polynomial cs x.val

def hornerSlope (cs : List R) (x : Point) : R :=
  polynomialDerivative cs x.val

theorem horner_extends (cs : List R) :
    Extends (polynomial cs) (hornerCurve cs) :=
  fun _ => rfl

theorem horner_unit_deriv_from_der9133 (cs : List R) (a : Point) :
    HasUnitDerivAt (hornerCurve cs) a (hornerSlope cs a) :=
  restrict_derivative (horner_extends cs) (polynomial_derivative cs a.val)

def polyUnitBound : List R → R
  | [] => 0
  | c :: cs => mag c + polyUnitBound cs

theorem polyUnitBound_nonneg (cs : List R) : 0 ≤ polyUnitBound cs := by
  induction cs with
  | nil => exact le_refl 0
  | cons c cs ih =>
    simpa only [polyUnitBound, AddCommMonoid.zero_add] using add_le_add (mag_nonneg c) ih

theorem hornerCurve_bounded (cs : List R) : BoundedBy (hornerCurve cs) (polyUnitBound cs) := by
  induction cs with
  | nil => exact boundedBy_zero
  | cons c cs ih =>
    intro x
    change mag (c + x.val * hornerCurve cs x) ≤ mag c + polyUnitBound cs
    have hm : mag (x.val * hornerCurve cs x) ≤ polyUnitBound cs := by
      rw [mag_mul]
      have h1 := mul_le_right (unitPoint_mag_le_one x) (mag_nonneg (hornerCurve cs x))
      rw [Semiring.one_mul] at h1
      exact le_trans h1 (ih x)
    exact le_trans (mag_add c _) (add_le_add (le_refl _) hm)

def polyDerivUnitBound : List R → R
  | [] => 0
  | _ :: cs => polyUnitBound cs + polyDerivUnitBound cs

theorem polyDerivUnitBound_nonneg (cs : List R) : 0 ≤ polyDerivUnitBound cs := by
  induction cs with
  | nil => exact le_refl 0
  | cons _ cs ih =>
    simpa only [polyDerivUnitBound, AddCommMonoid.zero_add] using
      add_le_add (polyUnitBound_nonneg cs) ih

theorem hornerSlope_bounded (cs : List R) : BoundedBy (hornerSlope cs) (polyDerivUnitBound cs) := by
  induction cs with
  | nil => exact boundedBy_zero
  | cons _ cs ih =>
    intro x
    change mag (hornerCurve cs x + x.val * hornerSlope cs x) ≤
      polyUnitBound cs + polyDerivUnitBound cs
    have hm : mag (x.val * hornerSlope cs x) ≤ polyDerivUnitBound cs := by
      rw [mag_mul]
      have h1 := mul_le_right (unitPoint_mag_le_one x) (mag_nonneg (hornerSlope cs x))
      rw [Semiring.one_mul] at h1
      exact le_trans h1 (ih x)
    exact le_trans (mag_add _ _) (add_le_add (hornerCurve_bounded cs x) hm)

def polyRemLip : List R → R
  | [] => 0
  | _ :: cs => polyDerivUnitBound cs + (polyRemLip cs + polyRemLip cs)

theorem polyRemLip_nonneg (cs : List R) : 0 ≤ polyRemLip cs := by
  induction cs with
  | nil => exact le_refl 0
  | cons _ cs ih =>
    have h2 : 0 ≤ polyRemLip cs + polyRemLip cs := by
      simpa only [AddCommMonoid.zero_add] using add_le_add ih ih
    simpa only [polyRemLip, AddCommMonoid.zero_add] using
      add_le_add (polyDerivUnitBound_nonneg cs) h2

theorem polyRemLip_const (c : R) : polyRemLip [c] = 0 := by
  simp only [polyRemLip, polyDerivUnitBound, AddCommMonoid.add_zero]

theorem polyRemLip_affine (c0 c1 : R) : polyRemLip [c0, c1] = 0 := by
  simp only [polyRemLip, polyDerivUnitBound, polyUnitBound, AddCommMonoid.add_zero]

theorem polyRemLip_quadratic (c0 c1 c2 : R) : polyRemLip [c0, c1, c2] = mag c2 := by
  simp only [polyRemLip, polyDerivUnitBound, polyUnitBound, AddCommMonoid.add_zero]

theorem horner_cons_remainder (c : R) (cs : List R) (x y : Point) :
    remainder (hornerCurve (c :: cs)) (hornerSlope (c :: cs)) x y =
      (y.val - x.val) * increment (hornerCurve cs) x y +
      x.val * remainder (hornerCurve cs) (hornerSlope cs) x y := by
  change (c + y.val * polynomial cs y.val - (c + x.val * polynomial cs x.val)) -
      (polynomial cs x.val + x.val * polynomialDerivative cs x.val) * (y.val - x.val) =
    (y.val - x.val) * (polynomial cs y.val - polynomial cs x.val) +
      x.val * ((polynomial cs y.val - polynomial cs x.val) -
        polynomialDerivative cs x.val * (y.val - x.val))
  rw [shared_left_sub (y.val * polynomial cs y.val) (x.val * polynomial cs x.val) c]
  rw [← product_error y.val x.val (polynomial cs y.val) (polynomial cs x.val)]
  have hl : (polynomial cs x.val + x.val * polynomialDerivative cs x.val) * (y.val - x.val) =
      (y.val - x.val) * polynomial cs x.val +
      x.val * (polynomialDerivative cs x.val * (y.val - x.val)) := by
    rw [Semiring.right_distrib]
    ac_rfl
  rw [hl, CommRing.mul_comm (polynomial cs y.val - polynomial cs x.val) x.val]
  have hsub (p q r s : R) : (p + q + r) - (q + s) = p + (r - s) := by
    calc
      (p + q + r) - (q + s)
        = (q + -q) + (p + (r + -s)) := by
            simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add]
            ac_rfl
      _ = p + (r - s) := by
            rw [AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add, ← Ring.sub_eq_add_neg]
  rw [hsub, ← mul_sub]

def hornerModulus (cs : List R) : Modulus R :=
  lipschitzModulus (polyRemLip cs) (polyRemLip_nonneg cs)

theorem hornerModulus_value (cs : List R) (t : R) :
    (hornerModulus cs).value t = polyRemLip cs * t := rfl

theorem horner_linear_control (cs : List R) :
    LinearControl (hornerCurve cs) (hornerSlope cs) (hornerModulus cs) := by
  induction cs with
  | nil =>
    intro x y
    rw [hornerModulus_value]
    change mag ((0 - 0) - 0 * (y.val - x.val)) ≤ mag (y.val - x.val) * (0 * mag (y.val - x.val))
    simp only [AddCommGroup.sub_self, Semiring.zero_mul, Semiring.mul_zero, mag_zero]
    exact le_refl (0 : R)
  | cons c cs ih =>
    intro x y
    let t := mag (y.val - x.val)
    have ht0 : 0 ≤ t := mag_nonneg (y.val - x.val)
    rw [horner_cons_remainder]
    have hinc := increment_bound_of_control ih (hornerSlope_bounded cs) x y
    have hlip : lipConst (polyDerivUnitBound cs) (hornerModulus cs) =
        polyDerivUnitBound cs + polyRemLip cs := by
      unfold lipConst hornerModulus
      rw [lipschitzModulus_value, Semiring.mul_one]
    rw [hlip] at hinc
    have hb1 : mag ((y.val - x.val) * increment (hornerCurve cs) x y) ≤
        t * ((polyDerivUnitBound cs + polyRemLip cs) * t) := by
      rw [mag_mul]
      exact mul_le_left hinc ht0
    have hb2 : mag (x.val * remainder (hornerCurve cs) (hornerSlope cs) x y) ≤
        t * (polyRemLip cs * t) := by
      rw [mag_mul]
      have hx1 := mul_le_right (unitPoint_mag_le_one x)
        (mag_nonneg (remainder (hornerCurve cs) (hornerSlope cs) x y))
      rw [Semiring.one_mul] at hx1
      exact le_trans hx1 (ih x y)
    have hsum := le_trans (mag_add _ _) (add_le_add hb1 hb2)
    rw [hornerModulus_value, polyRemLip]
    have hrhs : t * ((polyDerivUnitBound cs + polyRemLip cs) * t) + t * (polyRemLip cs * t) =
        t * ((polyDerivUnitBound cs + (polyRemLip cs + polyRemLip cs)) * t) := by
      simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.add_assoc]
    rw [← hrhs]
    exact hsum

def polyScoreLip (csC csD : List R) : R :=
  ((1 + polyUnitBound csD) * polyRemLip csC + polyUnitBound csC * polyRemLip csD) +
  (polyDerivUnitBound csC + polyRemLip csC) * (polyDerivUnitBound csD + polyRemLip csD)

theorem polyScoreLip_nonneg (csC csD : List R) : 0 ≤ polyScoreLip csC csD := by
  unfold polyScoreLip
  have h1 : 0 ≤ 1 + polyUnitBound csD := by
    simpa only [AddCommMonoid.zero_add] using
      add_le_add (Preorder.le_of_lt OrderedRing.zero_lt_one) (polyUnitBound_nonneg csD)
  have ha := WitnessedDifference.ConstructiveOrderedField.mul_nonneg h1 (polyRemLip_nonneg csC)
  have hb := WitnessedDifference.ConstructiveOrderedField.mul_nonneg
    (polyUnitBound_nonneg csC) (polyRemLip_nonneg csD)
  have hc1 : 0 ≤ polyDerivUnitBound csC + polyRemLip csC := by
    simpa only [AddCommMonoid.zero_add] using
      add_le_add (polyDerivUnitBound_nonneg csC) (polyRemLip_nonneg csC)
  have hc2 : 0 ≤ polyDerivUnitBound csD + polyRemLip csD := by
    simpa only [AddCommMonoid.zero_add] using
      add_le_add (polyDerivUnitBound_nonneg csD) (polyRemLip_nonneg csD)
  have hc := WitnessedDifference.ConstructiveOrderedField.mul_nonneg hc1 hc2
  have hab : 0 ≤ (1 + polyUnitBound csD) * polyRemLip csC + polyUnitBound csC * polyRemLip csD := by
    simpa only [AddCommMonoid.zero_add] using add_le_add ha hb
  simpa only [AddCommMonoid.zero_add] using add_le_add hab hc

def hornerScoreModulus (csC csD : List R) : Modulus R :=
  lipschitzModulus (polyScoreLip csC csD) (polyScoreLip_nonneg csC csD)

theorem hornerScoreModulus_eq (csC csD : List R) (t : R) :
    (scoreModulus
      (hornerCurve_bounded csC) (hornerCurve_bounded csD)
      (hornerSlope_bounded csC) (hornerSlope_bounded csD)
      (hornerModulus csC) (hornerModulus csD)).value t =
    (hornerScoreModulus csC csD).value t := by
  rw [scoreModulus_value, hornerModulus_value, hornerModulus_value]
  unfold hornerScoreModulus polyScoreLip lipConst hornerModulus
  simp only [lipschitzModulus_value, Semiring.mul_one, Semiring.right_distrib]
  ac_rfl

theorem horner_score_control (csC csD : List R) :
    LinearControl (score (hornerCurve csC) (hornerCurve csD))
      (scoreSlope (hornerCurve csC) (hornerCurve csD) (hornerSlope csC) (hornerSlope csD))
      (hornerScoreModulus csC csD) := by
  apply control_mono_modulus
    (score_control
      (horner_linear_control csC) (horner_linear_control csD)
      (hornerCurve_bounded csC) (hornerCurve_bounded csD)
      (hornerSlope_bounded csC) (hornerSlope_bounded csD))
  intro t _
  rw [hornerScoreModulus_eq]
  exact le_refl _

theorem horner_score_dyadic_error_bound (csC csD : List R)
    {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    mag (score (hornerCurve csC) (hornerCurve csD) b -
      score (hornerCurve csC) (hornerCurve csD) a -
      (dyadicPartition a b hle n).sum
        (linear (scoreSlope (hornerCurve csC) (hornerCurve csD)
          (hornerSlope csC) (hornerSlope csD)))) ≤
      polyScoreLip csC csD * (((b.val - a.val) * (b.val - a.val)) / (order n : R)) := by
  have hb := dyadic_error_bound
    (score (hornerCurve csC) (hornerCurve csD))
    (scoreSlope (hornerCurve csC) (hornerCurve csD) (hornerSlope csC) (hornerSlope csD))
    (hornerScoreModulus csC csD)
    (horner_score_control csC csD) hle n
  unfold hornerScoreModulus at hb
  rw [lipschitzModulus_value] at hb
  have heq : (b.val - a.val) * (polyScoreLip csC csD * ((b.val - a.val) / (order n : R))) =
      polyScoreLip csC csD * (((b.val - a.val) * (b.val - a.val)) / (order n : R)) := by
    simp only [Field.div_eq_mul_inv]
    ac_rfl
  rw [heq] at hb
  exact hb

def polyScoreUnitDefectLip (csC csD : List R) : R :=
  (polyRemLip csC + polyUnitBound csC * polyRemLip csD) +
  (polyDerivUnitBound csC + polyRemLip csC) * (polyDerivUnitBound csD + polyRemLip csD)

theorem polyScoreUnitDefectLip_nonneg (csC csD : List R) :
    0 ≤ polyScoreUnitDefectLip csC csD := by
  unfold polyScoreUnitDefectLip
  have ha := polyRemLip_nonneg csC
  have hb := WitnessedDifference.ConstructiveOrderedField.mul_nonneg
    (polyUnitBound_nonneg csC) (polyRemLip_nonneg csD)
  have hc1 : 0 ≤ polyDerivUnitBound csC + polyRemLip csC := by
    simpa only [AddCommMonoid.zero_add] using
      add_le_add (polyDerivUnitBound_nonneg csC) (polyRemLip_nonneg csC)
  have hc2 : 0 ≤ polyDerivUnitBound csD + polyRemLip csD := by
    simpa only [AddCommMonoid.zero_add] using
      add_le_add (polyDerivUnitBound_nonneg csD) (polyRemLip_nonneg csD)
  have hc := WitnessedDifference.ConstructiveOrderedField.mul_nonneg hc1 hc2
  have hab : 0 ≤ polyRemLip csC + polyUnitBound csC * polyRemLip csD := by
    simpa only [AddCommMonoid.zero_add] using add_le_add ha hb
  simpa only [AddCommMonoid.zero_add] using add_le_add hab hc

def hornerScoreUnitDefectModulus (csC csD : List R) : Modulus R :=
  lipschitzModulus (polyScoreUnitDefectLip csC csD) (polyScoreUnitDefectLip_nonneg csC csD)

theorem hornerScoreUnitDefectModulus_eq (csC csD : List R)
    (hD0 : ∀ x : Point, 0 ≤ hornerCurve csD x)
    (hD1 : ∀ x : Point, hornerCurve csD x ≤ 1) (t : R) :
    (scoreUnitDefectModulus
      (hornerCurve_bounded csC) hD0 hD1
      (hornerSlope_bounded csC) (hornerSlope_bounded csD)
      (hornerModulus csC) (hornerModulus csD)).value t =
    (hornerScoreUnitDefectModulus csC csD).value t := by
  rw [scoreUnitDefectModulus_value, hornerModulus_value, hornerModulus_value]
  unfold hornerScoreUnitDefectModulus polyScoreUnitDefectLip lipConst hornerModulus
  simp only [lipschitzModulus_value, Semiring.one_mul, Semiring.mul_one, Semiring.right_distrib]
  ac_rfl

theorem horner_score_unit_defect_control (csC csD : List R)
    (hD0 : ∀ x : Point, 0 ≤ hornerCurve csD x)
    (hD1 : ∀ x : Point, hornerCurve csD x ≤ 1) :
    LinearControl (score (hornerCurve csC) (hornerCurve csD))
      (scoreSlope (hornerCurve csC) (hornerCurve csD) (hornerSlope csC) (hornerSlope csD))
      (hornerScoreUnitDefectModulus csC csD) := by
  apply control_mono_modulus
    (score_control_unit_defect
      (horner_linear_control csC) (horner_linear_control csD)
      (hornerCurve_bounded csC) hD0 hD1
      (hornerSlope_bounded csC) (hornerSlope_bounded csD))
  intro t _
  rw [hornerScoreUnitDefectModulus_eq csC csD hD0 hD1]
  exact le_refl _

theorem horner_score_unit_defect_dyadic_error_bound (csC csD : List R)
    (hD0 : ∀ x : Point, 0 ≤ hornerCurve csD x)
    (hD1 : ∀ x : Point, hornerCurve csD x ≤ 1)
    {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    mag (score (hornerCurve csC) (hornerCurve csD) b -
      score (hornerCurve csC) (hornerCurve csD) a -
      (dyadicPartition a b hle n).sum
        (linear (scoreSlope (hornerCurve csC) (hornerCurve csD)
          (hornerSlope csC) (hornerSlope csD)))) ≤
      polyScoreUnitDefectLip csC csD * (((b.val - a.val) * (b.val - a.val)) / (order n : R)) := by
  have hb := dyadic_error_bound
    (score (hornerCurve csC) (hornerCurve csD))
    (scoreSlope (hornerCurve csC) (hornerCurve csD) (hornerSlope csC) (hornerSlope csD))
    (hornerScoreUnitDefectModulus csC csD)
    (horner_score_unit_defect_control csC csD hD0 hD1) hle n
  unfold hornerScoreUnitDefectModulus at hb
  rw [lipschitzModulus_value] at hb
  have heq : (b.val - a.val) * (polyScoreUnitDefectLip csC csD * ((b.val - a.val) / (order n : R))) =
      polyScoreUnitDefectLip csC csD * (((b.val - a.val) * (b.val - a.val)) / (order n : R)) := by
    simp only [Field.div_eq_mul_inv]
    ac_rfl
  rw [heq] at hb
  exact hb

theorem horner_score_unit_defect_oriented_dyadic_error_bound (csC csD : List R)
    (hD0 : ∀ x : Point, 0 ≤ hornerCurve csD x)
    (hD1 : ∀ x : Point, hornerCurve csD x ≤ 1)
    (x y : Point) (n : Nat) :
    mag (increment (score (hornerCurve csC) (hornerCurve csD)) x y -
      orientedDyadicSum
        (scoreSlope (hornerCurve csC) (hornerCurve csD)
          (hornerSlope csC) (hornerSlope csD)) x y n) ≤
      polyScoreUnitDefectLip csC csD *
        ((mag (y.val - x.val) * mag (y.val - x.val)) / (order n : R)) := by
  have hb := oriented_dyadic_error_bound
    (score (hornerCurve csC) (hornerCurve csD))
    (scoreSlope (hornerCurve csC) (hornerCurve csD) (hornerSlope csC) (hornerSlope csD))
    (hornerScoreUnitDefectModulus csC csD)
    (horner_score_unit_defect_control csC csD hD0 hD1) x y n
  unfold hornerScoreUnitDefectModulus at hb
  rw [lipschitzModulus_value] at hb
  have heq : mag (y.val - x.val) *
      (polyScoreUnitDefectLip csC csD * (mag (y.val - x.val) / (order n : R))) =
      polyScoreUnitDefectLip csC csD *
        ((mag (y.val - x.val) * mag (y.val - x.val)) / (order n : R)) := by
    simp only [Field.div_eq_mul_inv]
    ac_rfl
  rw [heq] at hb
  exact hb

/-! ### Concrete nontrivial rational polynomial score curves on Q -/

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ActivationScore (mid mid_interior)

def qLit (num : Int) (den : Nat) (hden : 0 < den) : Q :=
  Q.mk ⟨num, Int.ofNat den, Int.ofNat_lt.mpr hden⟩

theorem sq_nonneg_field {S : Type u} [Field S] [LE S] [LT S] [LawfulOrderLT S]
    [IsLinearOrder S] [OrderedRing S] [DecidableLE S] (y : S) : 0 ≤ y * y := by
  by_cases hy : 0 ≤ y
  · exact WitnessedDifference.ConstructiveOrderedField.mul_nonneg hy hy
  · have hny := WitnessedDifference.ConstructiveOrderedField.le_of_not_le hy
    exact WitnessedDifference.ConstructiveOrderedField.mul_nonneg_of_nonpos_of_nonpos hny hny

/-- Example 1: C1(x) = 1/5 + (4/5)x - (1/4)x^2, D1(x) = 1/10 + (1/5)x + (3/10)x^2. -/
def quadCapCoeffs : List Q :=
  [qLit 1 5 (by decide), qLit 4 5 (by decide), qLit (-1) 4 (by decide)]

def quadDefCoeffs : List Q :=
  [qLit 1 10 (by decide), qLit 1 5 (by decide), qLit 3 10 (by decide)]

def quadCap : UnitPoint Q → Q := hornerCurve quadCapCoeffs
def quadDef : UnitPoint Q → Q := hornerCurve quadDefCoeffs
def quadCapSlope : UnitPoint Q → Q := hornerSlope quadCapCoeffs
def quadDefSlope : UnitPoint Q → Q := hornerSlope quadDefCoeffs
def quadScore : UnitPoint Q → Q := score quadCap quadDef
def quadScoreSlope : UnitPoint Q → Q := scoreSlope quadCap quadDef quadCapSlope quadDefSlope

theorem poly3_eval {S : Type u} [Field S] (c0 c1 c2 y : S) :
    polynomial [c0, c1, c2] y = c0 + y * (c1 + y * (c2 + y * 0)) := rfl

theorem quadDef_nonneg (x : UnitPoint Q) : 0 ≤ quadDef x := by
  unfold quadDef quadDefCoeffs hornerCurve
  rw [poly3_eval]
  have hx0 := x.property.1
  have h2 : (0 : Q) ≤ qLit 1 5 (by decide) + x.val * (qLit 3 10 (by decide) + x.val * 0) := by
    rw [Semiring.mul_zero, AddCommMonoid.add_zero]
    have hm := WitnessedDifference.ConstructiveOrderedField.mul_nonneg hx0
      (show (0 : Q) ≤ qLit 3 10 (by decide) by decide)
    have hc1 : (0 : Q) ≤ qLit 1 5 (by decide) := by decide
    simpa only [AddCommMonoid.zero_add] using add_le_add hc1 hm
  have hm2 := WitnessedDifference.ConstructiveOrderedField.mul_nonneg hx0 h2
  have hc0 : (0 : Q) ≤ qLit 1 10 (by decide) := by decide
  simpa only [AddCommMonoid.zero_add] using add_le_add hc0 hm2

theorem quadDef_le_one (x : UnitPoint Q) : quadDef x ≤ 1 := by
  have hb := hornerCurve_bounded quadDefCoeffs x
  have hle := le_trans (le_mag (quadDef x)) hb
  exact le_trans hle (show polyUnitBound quadDefCoeffs ≤ (1 : Q) by decide)

theorem quadScore_both_terms_active :
    quadCapSlope leftEnd * (1 - quadDef leftEnd) = qLit 18 25 (by decide) ∧
    quadCapSlope midpoint * (1 - quadDef midpoint) = qLit 319 800 (by decide) ∧
    quadCapSlope rightEnd * (1 - quadDef rightEnd) = qLit 3 25 (by decide) ∧
    -(quadCap leftEnd * quadDefSlope leftEnd) = qLit (-1) 25 (by decide) ∧
    -(quadCap midpoint * quadDefSlope midpoint) = qLit (-43) 160 (by decide) ∧
    -(quadCap rightEnd * quadDefSlope rightEnd) = qLit (-3) 5 (by decide) ∧
    quadScoreSlope leftEnd > 0 ∧
    quadScoreSlope rightEnd < 0 := by
  decide

theorem quadScore_lip_constants :
    polyScoreLip quadCapCoeffs quadDefCoeffs = qLit 62 25 (by decide) ∧
    polyScoreUnitDefectLip quadCapCoeffs quadDefCoeffs = qLit 233 100 (by decide) := by
  decide

theorem quadScore_dyadic_error_bound {a b : UnitPoint Q} (hle : a.val ≤ b.val) (n : Nat) :
    mag (quadScore b - quadScore a -
      (dyadicPartition a b hle n).sum (linear quadScoreSlope)) ≤
      qLit 233 100 (by decide) * (((b.val - a.val) * (b.val - a.val)) / (order n : Q)) := by
  have hb := horner_score_unit_defect_dyadic_error_bound
    quadCapCoeffs quadDefCoeffs quadDef_nonneg quadDef_le_one hle n
  have hlip : polyScoreUnitDefectLip quadCapCoeffs quadDefCoeffs = qLit 233 100 (by decide) :=
    quadScore_lip_constants.2
  rw [hlip] at hb
  exact hb

theorem quadScore_dyadic_converges {a b : UnitPoint Q} (hle : a.val ≤ b.val) :
    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear quadScoreSlope))
      (quadScore b - quadScore a) :=
  rat_dyadic_converges quadScore quadScoreSlope
    (hornerScoreUnitDefectModulus quadCapCoeffs quadDefCoeffs)
    (horner_score_unit_defect_control quadCapCoeffs quadDefCoeffs quadDef_nonneg quadDef_le_one)
    hle

/-- Example 2: C2(x) = 1/4 + (1/2)x + (1/4)x^2, D2(x) = x - (1/4)x^2, with interior max at 1/2. -/
def balancedCapCoeffs : List Q :=
  [qLit 1 4 (by decide), qLit 1 2 (by decide), qLit 1 4 (by decide)]

def balancedDefCoeffs : List Q :=
  [0, 1, qLit (-1) 4 (by decide)]

def balancedCap : UnitPoint Q → Q := hornerCurve balancedCapCoeffs
def balancedDef : UnitPoint Q → Q := hornerCurve balancedDefCoeffs
def balancedCapSlope : UnitPoint Q → Q := hornerSlope balancedCapCoeffs
def balancedDefSlope : UnitPoint Q → Q := hornerSlope balancedDefCoeffs
def balancedScore : UnitPoint Q → Q := score balancedCap balancedDef
def balancedScoreSlope : UnitPoint Q → Q :=
  scoreSlope balancedCap balancedDef balancedCapSlope balancedDefSlope

theorem balancedDef_nonneg (x : UnitPoint Q) : 0 ≤ balancedDef x := by
  have hx0 := x.property.1
  have hx1 := x.property.2
  have hsub : (0 : Q) ≤ 1 + x.val * qLit (-1) 4 (by decide) := by
    have hmul : x.val * qLit 1 4 (by decide) ≤ 1 * qLit 1 4 (by decide) :=
      mul_le_right hx1 (by decide)
    have hle1 : x.val * qLit 1 4 (by decide) ≤ 1 :=
      le_trans hmul (by decide)
    have hneg : qLit (-1) 4 (by decide) = -qLit 1 4 (by decide) := by decide
    rw [hneg, Ring.mul_neg, ← Ring.sub_eq_add_neg]
    exact sub_nonneg_iff.mpr hle1
  have hprod := WitnessedDifference.ConstructiveOrderedField.mul_nonneg hx0 hsub
  unfold balancedDef balancedDefCoeffs hornerCurve
  rw [poly3_eval, Semiring.mul_zero, AddCommMonoid.add_zero, AddCommMonoid.zero_add]
  exact hprod

theorem balancedDef_le_one (x : UnitPoint Q) : balancedDef x ≤ 1 := by
  have hx0 := x.property.1
  have hx1 := x.property.2
  have hnp : x.val * (x.val * qLit (-1) 4 (by decide)) ≤ 0 := by
    have hsq := WitnessedDifference.ConstructiveOrderedField.mul_nonneg hx0 hx0
    have hm : (x.val * x.val) * qLit (-1) 4 (by decide) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsq (by decide)
    simpa only [Semiring.mul_assoc] using hm
  unfold balancedDef balancedDefCoeffs hornerCurve
  rw [poly3_eval, Semiring.mul_zero, AddCommMonoid.add_zero, AddCommMonoid.zero_add,
    Semiring.left_distrib, Semiring.mul_one]
  simpa only [AddCommMonoid.add_zero] using add_le_add hx1 hnp

theorem diff_of_squares {S : Type u} [CommRing S] (a b : S) :
    (a + b) * (a - b) = a * a - b * b := by
  calc
    (a + b) * (a - b)
      = (b * a + -(a * b)) + (a * a + -(b * b)) := by
          simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
            Ring.mul_neg, AddCommGroup.neg_add]
          ac_rfl
    _ = a * a - b * b := by
          rw [CommRing.mul_comm b a, AddCommGroup.add_neg_cancel,
            AddCommMonoid.zero_add, ← Ring.sub_eq_add_neg]

theorem balancedCap_ring_id {S : Type u} [CommRing S] (c xv : S) :
    c + xv * ((c + c) + xv * c) = c * ((1 + xv) * (1 + xv)) := by
  simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.one_mul, Semiring.mul_one]
  ac_rfl

theorem balancedDef_ring_id {S : Type u} [CommRing S] (c xv : S) :
    (c + c + c + c) - xv * ((c + c + c + c) + xv * (-c)) =
      c * (((1 + 1) - xv) * ((1 + 1) - xv)) := by
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
    Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg,
    Semiring.one_mul, Semiring.mul_one]
  ac_rfl

theorem balancedCap_factored_val (xv : Q) :
    qLit 1 4 (by decide) + xv * (qLit 1 2 (by decide) + xv * (qLit 1 4 (by decide) + xv * 0)) =
      qLit 1 4 (by decide) * ((1 + xv) * (1 + xv)) := by
  rw [Semiring.mul_zero, AddCommMonoid.add_zero]
  have hc : qLit 1 2 (by decide) = qLit 1 4 (by decide) + qLit 1 4 (by decide) := by decide
  rw [hc]
  exact balancedCap_ring_id (qLit 1 4 (by decide)) xv

theorem one_sub_balancedDef_factored_val (xv : Q) :
    1 - (0 + xv * (1 + xv * (qLit (-1) 4 (by decide) + xv * 0))) =
      qLit 1 4 (by decide) * ((2 - xv) * (2 - xv)) := by
  rw [Semiring.mul_zero, AddCommMonoid.add_zero, AddCommMonoid.zero_add]
  let c := qLit 1 4 (by decide)
  have h4 : (1 : Q) = c + c + c + c := by decide
  have hn : qLit (-1) 4 (by decide) = -c := by decide
  have h2 : (2 : Q) = 1 + 1 := by decide
  rw [hn, h2]
  conv => lhs; arg 1; rw [h4]
  conv => lhs; arg 2; arg 2; arg 1; rw [h4]
  exact balancedDef_ring_id c xv

theorem balanced_quad_step_val (xv : Q) :
    (1 + xv) * (2 - xv) =
      qLit 9 4 (by decide) - (xv - qLit 1 2 (by decide)) * (xv - qLit 1 2 (by decide)) := by
  let a := qLit 3 2 (by decide)
  let b := xv - qLit 1 2 (by decide)
  have hsum : 1 + xv = a + b := by
    have h1 : (1 : Q) = a + -qLit 1 2 (by decide) := by decide
    conv => lhs; arg 1; rw [h1]
    simp only [b, Ring.sub_eq_add_neg]
    ac_rfl
  have hdiff : 2 - xv = a - b := by
    have h2 : (2 : Q) = a + qLit 1 2 (by decide) := by decide
    conv => lhs; arg 1; rw [h2]
    simp only [b, Ring.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]
    ac_rfl
  have ha2 : a * a = qLit 9 4 (by decide) := by decide
  rw [hsum, hdiff, diff_of_squares a b, ha2]

theorem balancedScore_factored (x : UnitPoint Q) :
    balancedScore x =
      qLit 1 16 (by decide) *
        (((qLit 9 4 (by decide) - (x.val - mid) * (x.val - mid))) *
         ((qLit 9 4 (by decide) - (x.val - mid) * (x.val - mid)))) := by
  unfold balancedScore score balancedCap balancedDef balancedCapCoeffs balancedDefCoeffs hornerCurve
  rw [poly3_eval, poly3_eval, balancedCap_factored_val, one_sub_balancedDef_factored_val]
  have hmid : mid = qLit 1 2 (by decide) := by decide
  have hc16 : qLit 1 4 (by decide) * qLit 1 4 (by decide) = qLit 1 16 (by decide) := by decide
  rw [hmid, ← balanced_quad_step_val, ← hc16]
  ac_rfl

theorem balancedScore_le_midpoint (x : UnitPoint Q) :
    balancedScore x ≤ balancedScore midpoint := by
  have hx0 := x.property.1
  have hx1 := x.property.2
  let u := qLit 9 4 (by decide) - (x.val - mid) * (x.val - mid)
  have hsq : (0 : Q) ≤ (x.val - mid) * (x.val - mid) := sq_nonneg_field (x.val - mid)
  have hu_le : u ≤ qLit 9 4 (by decide) := by
    have h := sub_mono (le_refl (qLit 9 4 (by decide))) hsq
    have h0 : qLit 9 4 (by decide) - 0 = qLit 9 4 (by decide) := by decide
    rw [h0] at h
    exact h
  have hdiff_le : (x.val - mid) * (x.val - mid) ≤ qLit 1 4 (by decide) := by
    by_cases hxm : mid ≤ x.val
    · have hd0 : 0 ≤ x.val - mid := sub_nonneg_iff.mpr hxm
      have hd1 : x.val - mid ≤ mid := by
        have hs := sub_mono hx1 (le_refl mid)
        have hm1 : (1 : Q) - mid = mid := by decide
        rw [hm1] at hs
        exact hs
      have hm1 := mul_le_right hd1 hd0
      have hm2 := mul_le_left hd1 (show (0 : Q) ≤ mid by decide)
      exact le_trans (le_trans hm1 hm2) (by decide)
    · have hmx := WitnessedDifference.ConstructiveOrderedField.le_of_not_le hxm
      have hd0 : 0 ≤ mid - x.val := sub_nonneg_iff.mpr hmx
      have hd1 : mid - x.val ≤ mid := by
        have hs := sub_mono (le_refl mid) hx0
        have hm0 : mid - 0 = mid := by decide
        rw [hm0] at hs
        exact hs
      have heq : (x.val - mid) * (x.val - mid) = (mid - x.val) * (mid - x.val) := by
        rw [← AddCommGroup.neg_sub mid x.val, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]
      rw [heq]
      have hm1 := mul_le_right hd1 hd0
      have hm2 := mul_le_left hd1 (show (0 : Q) ≤ mid by decide)
      exact le_trans (le_trans hm1 hm2) (by decide)
  have hu0 : (0 : Q) ≤ u := by
    have hs := sub_mono (show qLit 1 4 (by decide) ≤ qLit 9 4 (by decide) by decide) hdiff_le
    have hc : qLit 1 4 (by decide) - qLit 1 4 (by decide) = 0 := by decide
    rw [hc] at hs
    exact hs
  have hu2 : u * u ≤ qLit 9 4 (by decide) * qLit 9 4 (by decide) :=
    le_trans (mul_le_right hu_le hu0) (mul_le_left hu_le (by decide))
  have hscale := mul_le_left hu2 (show (0 : Q) ≤ qLit 1 16 (by decide) by decide)
  have hmid_val : balancedScore midpoint =
      qLit 1 16 (by decide) * (qLit 9 4 (by decide) * qLit 9 4 (by decide)) := by decide
  rw [balancedScore_factored x, hmid_val]
  exact hscale

theorem balancedScore_unit_maximum : UnitMax balancedScore midpoint :=
  ⟨1, by decide, fun x _ => balancedScore_le_midpoint x⟩

theorem balancedScore_both_terms_active :
    balancedCapSlope leftEnd * (1 - balancedDef leftEnd) = qLit 1 2 (by decide) ∧
    balancedCapSlope midpoint * (1 - balancedDef midpoint) = qLit 27 64 (by decide) ∧
    balancedCapSlope rightEnd * (1 - balancedDef rightEnd) = qLit 1 4 (by decide) ∧
    -(balancedCap leftEnd * balancedDefSlope leftEnd) = qLit (-1) 4 (by decide) ∧
    -(balancedCap midpoint * balancedDefSlope midpoint) = qLit (-27) 64 (by decide) ∧
    -(balancedCap rightEnd * balancedDefSlope rightEnd) = qLit (-1) 2 (by decide) := by
  decide

theorem balancedScore_interior_balance :
    balancedCapSlope midpoint * (1 - balancedDef midpoint) =
      balancedCap midpoint * balancedDefSlope midpoint ∧
    balancedCapSlope midpoint * (1 - balancedDef midpoint) = qLit 27 64 (by decide) := by
  refine ⟨?_, by decide⟩
  exact score_controlled_interior_balance
    (horner_linear_control balancedCapCoeffs)
    (horner_linear_control balancedDefCoeffs)
    (hornerCurve_bounded balancedCapCoeffs)
    (hornerCurve_bounded balancedDefCoeffs)
    (hornerSlope_bounded balancedCapCoeffs)
    (hornerSlope_bounded balancedDefCoeffs)
    mid_interior.1 mid_interior.2 balancedScore_unit_maximum

theorem balancedScore_dyadic_error_bound {a b : UnitPoint Q} (hle : a.val ≤ b.val) (n : Nat) :
    mag (balancedScore b - balancedScore a -
      (dyadicPartition a b hle n).sum (linear balancedScoreSlope)) ≤
      qLit 43 16 (by decide) * (((b.val - a.val) * (b.val - a.val)) / (order n : Q)) := by
  have hb := horner_score_unit_defect_dyadic_error_bound
    balancedCapCoeffs balancedDefCoeffs balancedDef_nonneg balancedDef_le_one hle n
  have hlip : polyScoreUnitDefectLip balancedCapCoeffs balancedDefCoeffs = qLit 43 16 (by decide) := by
    decide
  rw [hlip] at hb
  exact hb

theorem balancedScore_dyadic_converges {a b : UnitPoint Q} (hle : a.val ≤ b.val) :
    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear balancedScoreSlope))
      (balancedScore b - balancedScore a) :=
  rat_dyadic_converges balancedScore balancedScoreSlope
    (hornerScoreUnitDefectModulus balancedCapCoeffs balancedDefCoeffs)
    (horner_score_unit_defect_control
      balancedCapCoeffs balancedDefCoeffs balancedDef_nonneg balancedDef_le_one)
    hle

theorem polyRemLip_cubic {S : Type u} [Field S] [LE S] [LT S] [LawfulOrderLT S]
    [IsLinearOrder S] [OrderedRing S] [DecidableLE S] (c0 c1 c2 c3 : S) :
    polyRemLip [c0, c1, c2, c3] =
      mag c2 + ((mag c3 + mag c3) + (mag c3 + mag c3)) := by
  simp only [polyRemLip, polyDerivUnitBound, polyUnitBound, AddCommMonoid.add_zero]
  ac_rfl

theorem hornerCurve_nonneg_of_coeffs {S : Type u} [Field S] [LE S] [LT S] [LawfulOrderLT S]
    [IsLinearOrder S] [OrderedRing S] [DecidableLE S] :
    ∀ (cs : List S), (∀ c, List.Mem c cs → 0 ≤ c) → ∀ (x : UnitPoint S), 0 ≤ hornerCurve cs x
  | [], _, _ => le_refl 0
  | c :: cs, hcs, x => by
    have hc : 0 ≤ c := hcs c (List.Mem.head cs)
    have htail : 0 ≤ hornerCurve cs x :=
      hornerCurve_nonneg_of_coeffs cs (fun d hd => hcs d (List.Mem.tail c hd)) x
    have hm : 0 ≤ x.val * hornerCurve cs x :=
      WitnessedDifference.ConstructiveOrderedField.mul_nonneg x.property.1 htail
    change 0 ≤ c + x.val * hornerCurve cs x
    simpa only [AddCommMonoid.zero_add] using add_le_add hc hm

/-- Example 3 (degree 3): C3(x) = 1/8 + (1/2)x + (1/4)x^2 + (1/8)x^3,
    D3(x) = 1/8 + (1/4)x + (1/8)x^2 + (1/8)x^3, exercising degree-3 Horner remainder doubling. -/
def cubicCapCoeffs : List Q :=
  [qLit 1 8 (by decide), qLit 1 2 (by decide), qLit 1 4 (by decide), qLit 1 8 (by decide)]

def cubicDefCoeffs : List Q :=
  [qLit 1 8 (by decide), qLit 1 4 (by decide), qLit 1 8 (by decide), qLit 1 8 (by decide)]

def cubicCap : UnitPoint Q → Q := hornerCurve cubicCapCoeffs
def cubicDef : UnitPoint Q → Q := hornerCurve cubicDefCoeffs
def cubicCapSlope : UnitPoint Q → Q := hornerSlope cubicCapCoeffs
def cubicDefSlope : UnitPoint Q → Q := hornerSlope cubicDefCoeffs
def cubicScore : UnitPoint Q → Q := score cubicCap cubicDef
def cubicScoreSlope : UnitPoint Q → Q :=
  scoreSlope cubicCap cubicDef cubicCapSlope cubicDefSlope

theorem cubicDef_nonneg (x : UnitPoint Q) : 0 ≤ cubicDef x :=
  hornerCurve_nonneg_of_coeffs cubicDefCoeffs (by decide) x

theorem cubicDef_le_one (x : UnitPoint Q) : cubicDef x ≤ 1 :=
  le_trans (le_trans (le_mag (cubicDef x)) (hornerCurve_bounded cubicDefCoeffs x))
    (show polyUnitBound cubicDefCoeffs ≤ (1 : Q) by decide)

theorem cubicScore_both_terms_active :
    cubicCapSlope leftEnd * (1 - cubicDef leftEnd) = qLit 7 16 (by decide) ∧
    cubicCapSlope rightEnd * (1 - cubicDef rightEnd) = qLit 33 64 (by decide) ∧
    -(cubicCap leftEnd * cubicDefSlope leftEnd) = qLit (-1) 32 (by decide) ∧
    -(cubicCap rightEnd * cubicDefSlope rightEnd) = qLit (-7) 8 (by decide) := by
  decide

theorem cubicScore_lip_constants :
    polyRemLip cubicCapCoeffs = qLit 3 4 (by decide) ∧
    polyRemLip cubicDefCoeffs = qLit 5 8 (by decide) ∧
    polyScoreUnitDefectLip cubicCapCoeffs cubicDefCoeffs = qLit 73 16 (by decide) := by
  decide

theorem cubicScore_dyadic_error_bound {a b : UnitPoint Q} (hle : a.val ≤ b.val) (n : Nat) :
    mag (cubicScore b - cubicScore a -
      (dyadicPartition a b hle n).sum (linear cubicScoreSlope)) ≤
      qLit 73 16 (by decide) * (((b.val - a.val) * (b.val - a.val)) / (order n : Q)) := by
  have hb := horner_score_unit_defect_dyadic_error_bound
    cubicCapCoeffs cubicDefCoeffs cubicDef_nonneg cubicDef_le_one hle n
  have hlip : polyScoreUnitDefectLip cubicCapCoeffs cubicDefCoeffs = qLit 73 16 (by decide) :=
    cubicScore_lip_constants.2.2
  rw [hlip] at hb
  exact hb

theorem cubicScore_dyadic_converges {a b : UnitPoint Q} (hle : a.val ≤ b.val) :
    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear cubicScoreSlope))
      (cubicScore b - cubicScore a) :=
  rat_dyadic_converges cubicScore cubicScoreSlope
    (hornerScoreUnitDefectModulus cubicCapCoeffs cubicDefCoeffs)
    (horner_score_unit_defect_control cubicCapCoeffs cubicDefCoeffs cubicDef_nonneg cubicDef_le_one)
    hle

end F2ScoreBounds
