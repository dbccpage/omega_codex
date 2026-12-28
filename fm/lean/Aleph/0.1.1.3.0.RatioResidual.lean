import Aleph.«0.0.0.0.0.Mark»
import Aleph.«0.1.1.0.1.PairQuotient»

/-!
# Ratio rung

This file restates the ratio rung of the ladder. It records the division
obstruction on `Int` (no integer doubles to one) and the loss of information in
`Nat` division (a witnessed pair of different numerators sharing one quotient);
it defines the pair representation `Ratio` with cross multiplication as the
matching test and shows that the refused halving is available there; it records
the modulus as the residual that a refused exact division keeps; and it notes
that the empty carrier raises no ratio question.

AuthorityEffect: None.

Terms: arithmetic and decidable equality come from the host `Int` and `Nat`
types; each `Ratio` carries the term `den_pos : 0 < den`; `residual_bounded`
holds on the term `hd : 0 < d`; `empty_carrier_no_ratio_pair` holds on
`Aleph.EmptyCarrier.Presentation`. The other results hold on no further terms.

Restates AnomalonCosmos/TheAleph/aleph.lean lines 633-685, the ratio and
residual material of that section; the fold and coordinate material of those
lines belongs to a later rung and is left out here.
-/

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
  have h := p.den_pos
  omega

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
