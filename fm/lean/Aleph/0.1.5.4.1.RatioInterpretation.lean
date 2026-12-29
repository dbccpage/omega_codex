import Aleph.«0.1.1.3.0.RatioResidual»
import Aleph.«0.1.5.4.0.GaussianLocalization»

/-!
# Positive-denominator ratios in the Gaussian localization

AuthorityEffect: None.

A host integer numerator and a positive natural denominator specify a real fraction.
The cross-product relation on these supplied pairs becomes equality in the constructed
field. Integer scaling agrees with multiplication in that field.
-/

set_option autoImplicit false

namespace Aleph.Arithmetic.Ratio

open Balance Gaussian GaussianFractions

/-- The real Gaussian integer represented by a host integer. -/
def realInteger (z : Int) : SnGauss := embedInt (intToBalInt z)

theorem realInteger_injective {z w : Int} (h : realInteger z = realInteger w) : z = w := by
  have e := congrArg balIntToInt (embedInt_inj h)
  simpa only [balIntToInt_intToBalInt] using e

theorem realInteger_mul (z w : Int) :
    realInteger (z * w) = gMul (realInteger z) (realInteger w) := by
  unfold realInteger
  rw [← embedInt_mul]
  apply congrArg embedInt
  apply balIntToInt_injective
  rw [balIntToInt_mul, balIntToInt_intToBalInt, balIntToInt_intToBalInt,
    balIntToInt_intToBalInt]

private theorem denominator_nonzero (p : Ratio) : realInteger (p.den : Int) ≠ gZero := by
  intro hz
  have e : (p.den : Int) = 0 := realInteger_injective hz
  have hpos := p.den_pos
  omega

def toGaussianFraction (p : Ratio) : SnGaussRat :=
  qMk (realInteger p.num) (realInteger (p.den : Int)) (denominator_nonzero p)

theorem toGaussianFraction_eq_iff (p q : Ratio) :
    toGaussianFraction p = toGaussianFraction q ↔ same p q := by
  constructor
  · intro h
    have e := Quotient.exact h
    change gMul (realInteger p.num) (realInteger (q.den : Int)) =
      gMul (realInteger q.num) (realInteger (p.den : Int)) at e
    rw [← realInteger_mul, ← realInteger_mul] at e
    exact realInteger_injective e
  · intro h
    apply qMk_sound
    rw [← realInteger_mul, ← realInteger_mul]
    exact congrArg realInteger h

theorem toGaussianFraction_ofInt (z : Int) :
    toGaussianFraction (ofInt z) = embedGauss (realInteger z) := rfl

theorem toGaussianFraction_scaleInt (z : Int) (p : Ratio) :
    toGaussianFraction (scaleInt z p) =
      qMul (toGaussianFraction (ofInt z)) (toGaussianFraction p) := by
  apply qMk_sound
  change gMul (realInteger (z * p.num)) (gMul gOne (realInteger (p.den : Int))) =
    gMul (gMul (realInteger z) (realInteger p.num)) (realInteger (p.den : Int))
  rw [realInteger_mul, gMul_one_left]

theorem toGaussianFraction_half : toGaussianFraction half = qHalf := rfl

/-- The embedding descends to the quotient `Rational` (`Quotient ratioSetoid`). -/
def rationalToGaussianFraction : Rational → SnGaussRat :=
  Quotient.lift toGaussianFraction (fun _ _ h => (toGaussianFraction_eq_iff _ _).mpr h)

theorem rationalToGaussianFraction_ofRatio (p : Ratio) :
    rationalToGaussianFraction (ofRatio p) = toGaussianFraction p := rfl

theorem rationalToGaussianFraction_injective :
    Function.Injective rationalToGaussianFraction := by
  intro a b h
  induction a using Quotient.ind with
  | _ p =>
    induction b using Quotient.ind with
    | _ q =>
      exact (ofRatio_eq_iff p q).mpr ((toGaussianFraction_eq_iff p q).mp h)

theorem rationalToGaussianFraction_mul (a b : Rational) :
    rationalToGaussianFraction (mulRat a b) =
      qMul (rationalToGaussianFraction a) (rationalToGaussianFraction b) := by
  induction a using Quotient.ind with
  | _ p =>
    induction b using Quotient.ind with
    | _ q =>
      apply qMk_sound
      rw [← realInteger_mul, ← realInteger_mul, ← realInteger_mul, ← realInteger_mul]
      change realInteger ((p.num * q.num) * ((p.den * q.den : Nat) : Int)) =
        realInteger ((p.num * q.num) * ((p.den : Int) * (q.den : Int)))
      rw [Int.natCast_mul]

#print axioms realInteger_injective
#print axioms realInteger_mul
#print axioms toGaussianFraction_eq_iff
#print axioms toGaussianFraction_ofInt
#print axioms toGaussianFraction_scaleInt
#print axioms toGaussianFraction_half
#print axioms rationalToGaussianFraction_ofRatio
#print axioms rationalToGaussianFraction_injective
#print axioms rationalToGaussianFraction_mul

end Aleph.Arithmetic.Ratio
