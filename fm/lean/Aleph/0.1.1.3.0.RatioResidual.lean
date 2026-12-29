import Aleph.«0.1.1.0.1.PairQuotient»
import Aleph.«0.0.0.0.1.Mark»

/-!
# Ratio rung

This file restates the ratio rung of the ladder. It records the division
obstruction on `Int` (no integer doubles to one) and the loss of information in
`Nat` division (a witnessed pair of different numerators sharing one quotient);
it defines the pair representation `Ratio` with cross multiplication as the
matching test and shows that the refused halving is available there; it records
the modulus as the residual that a refused exact division keeps; and it notes
that the empty carrier raises no ratio question.

Multiplication descends to the signed quotient. It is associative and
commutative, preserves integer multiplication, and cancels by any nonzero
factor.

AuthorityEffect: None.

Terms: arithmetic and decidable equality come from the host `Int` and `Nat`
types; each `Ratio` carries the term `den_pos : 0 < den`; `residual_bounded`
holds on the term `hd : 0 < d`; `empty_carrier_no_ratio_pair` holds on
`Aleph.EmptyCarrier.Presentation`. The other results hold on no further terms.

Restates AnomalonCosmos/TheAleph/aleph.lean lines 633-685, the ratio and
residual material of that section; the fold and coordinate material of those
lines belongs to a later rung and is left out here.
-/

set_option autoImplicit false

namespace Aleph.Arithmetic.Ratio

/-- There is no integer whose double is one. -/
theorem division_obstruction : ¬ ∃ x : Int, 2 * x = 1 := by
  intro h
  cases h with
  | intro x hx => omega

/-- Division on `Nat` drops information: two different numerators share a quotient. -/
theorem nat_div_loses_information : ∃ a b : Nat, a / 2 = b / 2 ∧ a ≠ b :=
  ⟨6, 7, by decide, by decide⟩

/-- A ratio pairs an integer numerator with a denominator carrying the term `0 < den`. -/
structure Ratio where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Two ratios match when their cross products agree. -/
def same (p q : Ratio) : Prop :=
  p.num * (q.den : Int) = q.num * (p.den : Int)

/-- An integer sits among the ratios with denominator one. -/
def ofInt (z : Int) : Ratio :=
  ⟨z, 1, Nat.one_pos⟩

/-- Scaling by an integer multiplies the numerator and keeps the denominator. -/
def scaleInt (z : Int) (p : Ratio) : Ratio :=
  ⟨z * p.num, p.den, p.den_pos⟩

/-- One half, the pair the integers do not reach. -/
def half : Ratio :=
  ⟨1, 2, by decide⟩

/-- Matching is the cross product test, read off the definition. -/
theorem same_def (p q : Ratio) :
    same p q ↔ p.num * (q.den : Int) = q.num * (p.den : Int) := Iff.rfl

/-- Every ratio matches itself. -/
theorem same_refl (p : Ratio) : same p p := rfl

/-- Matching reads the same in either order. -/
theorem same_symm {p q : Ratio} (h : same p q) : same q p := Eq.symm h

/-- Matching is transitive (this is where `q.den_pos : 0 < q.den` is spent). -/
theorem same_trans {p q r : Ratio} (hpq : same p q) (hqr : same q r) : same p r := by
  unfold same at hpq hqr ⊢
  have hq : (q.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
  have hmul : (p.num * (r.den : Int)) * (q.den : Int) =
      (r.num * (p.den : Int)) * (q.den : Int) := by
    calc
      (p.num * (r.den : Int)) * (q.den : Int)
          = (p.num * (q.den : Int)) * (r.den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (r.den : Int) (q.den : Int), ← Int.mul_assoc]
      _ = (q.num * (p.den : Int)) * (r.den : Int) := by rw [hpq]
      _ = (q.num * (r.den : Int)) * (p.den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (p.den : Int) (r.den : Int), ← Int.mul_assoc]
      _ = (r.num * (q.den : Int)) * (p.den : Int) := by rw [hqr]
      _ = (r.num * (p.den : Int)) * (q.den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (q.den : Int) (p.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hq hmul

theorem same_equivalence : Equivalence same :=
  ⟨same_refl, fun h => same_symm h, fun h1 h2 => same_trans h1 h2⟩

/-- Product of two ratios. -/
def mul (p q : Ratio) : Ratio :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

/-- Multiplicative inverse of a strictly positive ratio. -/
def invPos (p : Ratio) (hpos : 0 < p.num) : Ratio :=
  ⟨(p.den : Int), p.num.toNat, by omega⟩

theorem mul_invPos_same_one (p : Ratio) (hpos : 0 < p.num) :
    same (mul p (invPos p hpos)) (ofInt 1) := by
  unfold same mul invPos ofInt
  dsimp only
  have hn : (p.num.toNat : Int) = p.num := Int.toNat_of_nonneg (Int.le_of_lt hpos)
  simp only [Int.natCast_mul, Int.ofNat_one, hn, Int.mul_one, Int.one_mul]
  exact Int.mul_comm p.num (p.den : Int)

/-- Bridge between positive `Ratio` matching and `PairQuotient.pairRel posNatMulCCM`. -/
theorem pos_same_iff_pairRel (p q : Ratio) (hp : 0 < p.num) (hq : 0 < q.num) :
    same p q ↔
      Aleph.Arithmetic.PairQuotient.pairRel Aleph.Arithmetic.PairQuotient.posNatMulCCM
        (⟨p.num.toNat, by omega⟩, ⟨p.den, p.den_pos⟩)
        (⟨q.num.toNat, by omega⟩, ⟨q.den, q.den_pos⟩) := by
  unfold same Aleph.Arithmetic.PairQuotient.pairRel Aleph.Arithmetic.PairQuotient.posNatMulCCM
  have hpn : (p.num.toNat : Int) = p.num := Int.toNat_of_nonneg (Int.le_of_lt hp)
  have hqn : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg (Int.le_of_lt hq)
  constructor
  · intro h
    apply Subtype.ext
    dsimp only
    apply Int.ofNat.inj
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_mul, hpn, hqn,
      Int.mul_comm (p.den : Int) q.num]
    exact h
  · intro h
    have hnat : p.num.toNat * q.den = p.den * q.num.toNat := congrArg Subtype.val h
    have hint : ((p.num.toNat * q.den : Nat) : Int) = ((p.den * q.num.toNat : Nat) : Int) :=
      congrArg Int.ofNat hnat
    simp only [Int.natCast_mul, hpn, hqn] at hint
    rw [Int.mul_comm (p.den : Int) q.num] at hint
    exact hint

/-- On the term `den_pos`, a denominator is never zero. -/
theorem den_ne_zero (p : Ratio) : p.den ≠ 0 := by
  exact Nat.ne_of_gt p.den_pos

private theorem den_cast_ne_zero (p : Ratio) : (p.den : Int) ≠ 0 :=
  fun h => den_ne_zero p (Int.ofNat_inj.mp h)

/-- Cross multiplication is transitive because the common denominator is nonzero. -/
theorem same_trans {p q r : Ratio} (hpq : same p q) (hqr : same q r) : same p r := by
  unfold same at *
  apply Int.eq_of_mul_eq_mul_right (den_cast_ne_zero q)
  calc
    (p.num * (r.den : Int)) * (q.den : Int) =
        (p.num * (q.den : Int)) * (r.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (r.den : Int), ← Int.mul_assoc]
    _ = (q.num * (p.den : Int)) * (r.den : Int) := congrArg (· * (r.den : Int)) hpq
    _ = (q.num * (r.den : Int)) * (p.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (p.den : Int), ← Int.mul_assoc]
    _ = (r.num * (q.den : Int)) * (p.den : Int) := congrArg (· * (p.den : Int)) hqr
    _ = (r.num * (p.den : Int)) * (q.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (q.den : Int), ← Int.mul_assoc]

def ratioSetoid : Setoid Ratio :=
  ⟨same, ⟨same_refl, same_symm, same_trans⟩⟩

/-- Signed ratios, with equal cross products identified. -/
abbrev Rational := Quotient ratioSetoid

def ofRatio (p : Ratio) : Rational := Quotient.mk ratioSetoid p

theorem ofRatio_eq_iff (p q : Ratio) : ofRatio p = ofRatio q ↔ same p q :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := ratioSetoid) h⟩

def embedRatioInt (z : Int) : Rational := ofRatio (ofInt z)

theorem embedRatioInt_injective : Function.Injective embedRatioInt := by
  intro x y eq
  have cross := Quotient.exact (s := ratioSetoid) eq
  change x * 1 = y * 1 at cross
  simpa only [Int.mul_one] using cross

/-- Multiply numerators and positive denominators separately. -/
def Ratio.mul (p q : Ratio) : Ratio :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

theorem mul_respects {p p' q q' : Ratio} (hp : same p p') (hq : same q q') :
    same (p.mul q) (p'.mul q') := by
  unfold same at hp hq
  simp only [same, Ratio.mul, Int.natCast_mul]
  calc
    p.num * q.num * ((p'.den : Int) * (q'.den : Int)) =
        (p.num * (p'.den : Int)) * (q.num * (q'.den : Int)) := by ac_rfl
    _ = (p'.num * (p.den : Int)) * (q'.num * (q.den : Int)) := by rw [hp, hq]
    _ = p'.num * q'.num * ((p.den : Int) * (q.den : Int)) := by ac_rfl

def mulRat (x y : Rational) : Rational :=
  Quotient.liftOn₂ x y (fun p q => ofRatio (p.mul q))
    (fun _ _ _ _ hp hq => Quotient.sound (s := ratioSetoid) (mul_respects hp hq))

theorem mulRat_assoc (x y z : Rational) : mulRat (mulRat x y) z = mulRat x (mulRat y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro p q r
  apply Quotient.sound (s := ratioSetoid)
  change same ((p.mul q).mul r) (p.mul (q.mul r))
  simp only [same, Ratio.mul, Int.natCast_mul, Int.mul_assoc]

theorem mulRat_comm (x y : Rational) : mulRat x y = mulRat y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro p q
  apply Quotient.sound (s := ratioSetoid)
  change same (p.mul q) (q.mul p)
  simp only [same, Ratio.mul, Int.natCast_mul]
  ac_rfl

theorem mulRat_one (x : Rational) : mulRat x (embedRatioInt 1) = x := by
  refine Quotient.inductionOn x ?_
  intro p
  apply Quotient.sound (s := ratioSetoid)
  change same (p.mul (ofInt 1)) p
  simp only [same, Ratio.mul, ofInt, Nat.mul_one, Int.mul_one]

theorem embedRatioInt_mul (x y : Int) :
    embedRatioInt (x * y) = mulRat (embedRatioInt x) (embedRatioInt y) := rfl

theorem mulRat_cancel {z : Rational} (nonzero : z ≠ embedRatioInt 0) :
    Function.Injective (mulRat z) := by
  revert nonzero
  refine Quotient.inductionOn z ?_
  intro r nonzero x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q eq
  have num_ne_zero : r.num ≠ 0 := by
    intro num_eq_zero
    apply nonzero
    apply Quotient.sound (s := ratioSetoid)
    change same r (ofInt 0)
    simp only [same, ofInt, num_eq_zero, Int.zero_mul]
  have cross : same (r.mul p) (r.mul q) := Quotient.exact (s := ratioSetoid) eq
  simp only [same, Ratio.mul, Int.natCast_mul] at cross
  apply Quotient.sound (s := ratioSetoid)
  change p.num * (q.den : Int) = q.num * (p.den : Int)
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero num_ne_zero (den_cast_ne_zero r))
  calc
    (r.num * (r.den : Int)) * (p.num * (q.den : Int)) = _ := by
      calc
        _ = r.num * p.num * ((r.den : Int) * (q.den : Int)) := by ac_rfl
        _ = r.num * q.num * ((r.den : Int) * (p.den : Int)) := cross
        _ = _ := by ac_rfl

theorem scaleInt_respects (z : Int) {p q : Ratio} (h : same p q) :
    same (scaleInt z p) (scaleInt z q) := by
  change (z * p.num) * (q.den : Int) = (z * q.num) * (p.den : Int)
  rw [Int.mul_assoc, Int.mul_assoc]
  exact congrArg (z * ·) h

def scaleRat (z : Int) : Rational → Rational :=
  Quotient.lift (fun p => ofRatio (scaleInt z p))
    (fun _ _ h => Quotient.sound (s := ratioSetoid) (scaleInt_respects z h))

theorem scaleRat_cancel {z : Int} (nonzero : z ≠ 0) :
    Function.Injective (scaleRat z) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q h
  have cross : same (scaleInt z p) (scaleInt z q) := Quotient.exact (s := ratioSetoid) h
  change (z * p.num) * (q.den : Int) = (z * q.num) * (p.den : Int) at cross
  rw [Int.mul_assoc, Int.mul_assoc] at cross
  exact Quotient.sound (s := ratioSetoid) (Int.eq_of_mul_eq_mul_left nonzero cross)

theorem scaleRat_zero_not_injective : ¬ Function.Injective (scaleRat 0) := by
  intro injective
  exact Int.zero_ne_one (embedRatioInt_injective (injective
    (show scaleRat 0 (embedRatioInt 0) = scaleRat 0 (embedRatioInt 1) from rfl)))

/-- A positive natural ratio embeds into the signed ratio space. -/
def Ratio.ofPositivePair (p q : Aleph.Arithmetic.PairQuotient.PosNat) : Ratio :=
  ⟨(p.val : Int), q.val, q.property⟩

theorem positive_pair_same_iff (p q r s : Aleph.Arithmetic.PairQuotient.PosNat) :
    same (Ratio.ofPositivePair p q) (Ratio.ofPositivePair r s) ↔
      Aleph.Arithmetic.PairQuotient.pairRel Aleph.Arithmetic.PairQuotient.posNatMulCCM
        (p, q) (r, s) := by
  change (p.val : Int) * (s.val : Int) = (r.val : Int) * (q.val : Int) ↔
    Aleph.Arithmetic.PairQuotient.posNatMulCCM.op p s =
      Aleph.Arithmetic.PairQuotient.posNatMulCCM.op q r
  rw [← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_inj, Nat.mul_comm r.val q.val]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The halving refused on `Int` is available here: twice one half matches one. -/
theorem division_obstruction_removed : same (scaleInt 2 half) (ofInt 1) := by
  unfold same scaleInt ofInt half
  decide

/-- A refused exact division keeps a residual: divisor times quotient plus residual is the numerator. -/
theorem residual_retained (n d : Nat) : d * (n / d) + n % d = n :=
  Nat.div_add_mod n d

/-- On the term `hd : 0 < d`, the residual stays below the divisor. -/
theorem residual_bounded (n d : Nat) (hd : 0 < d) : n % d < d :=
  Nat.mod_lt n hd

/-- An exact division leaves residual zero. -/
theorem no_residual_of_exact {n d : Nat} (h : d ∣ n) : n % d = 0 := by
  have h' : ∃ c, n = d * c := h
  cases h' with
  | intro c hc =>
    subst hc
    exact Nat.mul_mod_right d c

/-- Residual zero returns us to an exact division. -/
theorem exact_of_no_residual {n d : Nat} (h : n % d = 0) : d ∣ n :=
  Nat.dvd_of_mod_eq_zero h

/-- Exactness and a zero residual say the same thing. -/
theorem exact_iff_no_residual (n d : Nat) : d ∣ n ↔ n % d = 0 :=
  ⟨no_residual_of_exact, exact_of_no_residual⟩

/-- Seven over two keeps the residual one and is not exact. -/
theorem seven_by_two_keeps_residual : 7 % 2 = 1 ∧ ¬ (2 ∣ 7) :=
  ⟨rfl, fun h => absurd ((exact_iff_no_residual 7 2).mp h) (by decide)⟩

/-- Seven over two, read back: divisor times quotient plus residual returns seven. -/
theorem seven_by_two_rebuilt : 2 * (7 / 2) + 7 % 2 = 7 :=
  residual_retained 7 2

/-- On the empty carrier there is no pair to compare, so no ratio question is raised. -/
theorem empty_carrier_no_ratio_pair
    (r : Aleph.EmptyCarrier.Presentation → Aleph.EmptyCarrier.Presentation → Prop) :
    ¬ ∃ a b, r a b :=
  Aleph.EmptyCarrier.no_witness r

#print axioms division_obstruction
#print axioms nat_div_loses_information
#print axioms same_refl
#print axioms same_symm
#print axioms same_trans
#print axioms same_equivalence
#print axioms den_ne_zero
#print axioms division_obstruction_removed
#print axioms mul_invPos_same_one
#print axioms pos_same_iff_pairRel
#print axioms residual_retained
#print axioms residual_bounded
#print axioms exact_iff_no_residual
#print axioms empty_carrier_no_ratio_pair

end Aleph.Arithmetic.Ratio

/-! ## Public theorem axiom census -/

#print axioms Aleph.Arithmetic.Ratio.den_ne_zero
#print axioms Aleph.Arithmetic.Ratio.division_obstruction
#print axioms Aleph.Arithmetic.Ratio.division_obstruction_removed
#print axioms Aleph.Arithmetic.Ratio.embedRatioInt_injective
#print axioms Aleph.Arithmetic.Ratio.embedRatioInt_mul
#print axioms Aleph.Arithmetic.Ratio.empty_carrier_no_ratio_pair
#print axioms Aleph.Arithmetic.Ratio.exact_iff_no_residual
#print axioms Aleph.Arithmetic.Ratio.exact_of_no_residual
#print axioms Aleph.Arithmetic.Ratio.mul_respects
#print axioms Aleph.Arithmetic.Ratio.mulRat_assoc
#print axioms Aleph.Arithmetic.Ratio.mulRat_cancel
#print axioms Aleph.Arithmetic.Ratio.mulRat_comm
#print axioms Aleph.Arithmetic.Ratio.mulRat_one
#print axioms Aleph.Arithmetic.Ratio.nat_div_loses_information
#print axioms Aleph.Arithmetic.Ratio.no_residual_of_exact
#print axioms Aleph.Arithmetic.Ratio.ofRatio_eq_iff
#print axioms Aleph.Arithmetic.Ratio.positive_pair_same_iff
#print axioms Aleph.Arithmetic.Ratio.residual_bounded
#print axioms Aleph.Arithmetic.Ratio.residual_retained
#print axioms Aleph.Arithmetic.Ratio.same_def
#print axioms Aleph.Arithmetic.Ratio.same_refl
#print axioms Aleph.Arithmetic.Ratio.same_symm
#print axioms Aleph.Arithmetic.Ratio.same_trans
#print axioms Aleph.Arithmetic.Ratio.scaleInt_respects
#print axioms Aleph.Arithmetic.Ratio.scaleRat_cancel
#print axioms Aleph.Arithmetic.Ratio.scaleRat_zero_not_injective
#print axioms Aleph.Arithmetic.Ratio.seven_by_two_keeps_residual
#print axioms Aleph.Arithmetic.Ratio.seven_by_two_rebuilt
