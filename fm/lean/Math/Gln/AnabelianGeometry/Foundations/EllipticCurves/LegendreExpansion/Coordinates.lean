import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.LaurentDerivation
noncomputable section
open Classical PowerSeries
namespace PadicSections.G.LocalCurveModels

section G0C
variable {R : Type} [CommRing R] (c : R)

def LegendreInverseUnitSeries : R⟦X⟧ := invOfUnit (LegendreUnitSeries c) 1

theorem legendreUnit_mul_inverseUnit : LegendreUnitSeries c * LegendreInverseUnitSeries c = 1 :=
  mul_invOfUnit _ _ (by rw [constantCoeff_legendreUnit]; simp)

theorem constantCoeff_legendreInverseUnit : constantCoeff (LegendreInverseUnitSeries c) = 1 := by
  have := congrArg constantCoeff (legendreUnit_mul_inverseUnit c)
  rwa [map_mul, constantCoeff_legendreUnit, one_mul, map_one] at this

theorem legendreInverseUnit_equation : LegendreInverseUnitSeries c = (LegendreInverseUnitSeries c - X ^ 2) * (LegendreInverseUnitSeries c - C c * X ^ 2) := by
  have hu := legendreUnit_equation c
  have hw := legendreUnit_mul_inverseUnit c
  linear_combination (LegendreInverseUnitSeries c) ^ 2 * hu -
    (LegendreInverseUnitSeries c + (1 + C c) * X ^ 2 * LegendreInverseUnitSeries c - C c * X ^ 4 * (1 + LegendreUnitSeries c * LegendreInverseUnitSeries c)) * hw

theorem isEven_legendreInverseUnit [IsDomain R] [CharZero R] : IsEvenPowerSeries (LegendreInverseUnitSeries c) := by
  have hu : rescale (-1 : R) (LegendreUnitSeries c) = LegendreUnitSeries c := by
    ext n
    rw [coeff_rescale]
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_mul]
    · rw [isEvenPowerSeries_legendreUnit c n h, mul_zero]
  have h1 : LegendreUnitSeries c * rescale (-1 : R) (LegendreInverseUnitSeries c) = 1 := by
    rw [← hu, ← map_mul, legendreUnit_mul_inverseUnit, map_one]
  have hW : rescale (-1 : R) (LegendreInverseUnitSeries c) = LegendreInverseUnitSeries c := by
    calc rescale (-1 : R) (LegendreInverseUnitSeries c) = (LegendreUnitSeries c * LegendreInverseUnitSeries c) * rescale (-1 : R) (LegendreInverseUnitSeries c) := by
          rw [legendreUnit_mul_inverseUnit, one_mul]
      _ = LegendreInverseUnitSeries c * (LegendreUnitSeries c * rescale (-1 : R) (LegendreInverseUnitSeries c)) := by ring
      _ = LegendreInverseUnitSeries c := by rw [h1, mul_one]
  intro n hn
  have := congrArg (PowerSeries.coeff n) hW
  rw [coeff_rescale, hn.neg_one_pow] at this
  have h2 : (2 : R) * PowerSeries.coeff n (LegendreInverseUnitSeries c) = 0 := by linear_combination -this
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

def LegendreXSeries : LaurentSeries R := HahnSeries.single (-2) 1 * HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c)
def LegendreYSeries : LaurentSeries R := -(HahnSeries.single (-3) 1 * HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c))

theorem legendreSeries_equation :
    LegendreYSeries c ^ 2 = LegendreXSeries c * (LegendreXSeries c - 1) * (LegendreXSeries c - HahnSeries.C c) := by
  set P := HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c) with hP
  set A : LaurentSeries R := HahnSeries.single (-2) 1
  set s2 : LaurentSeries R := HahnSeries.single ((2 : ℕ) : ℤ) 1
  have hs1 : A * s2 = 1 := by
    simp only [A, s2, HahnSeries.single_mul_single]; norm_num
  have hs3 : (HahnSeries.single (-3) 1 : LaurentSeries R) ^ 2 = A ^ 3 := by
    simp only [A, pow_two, pow_three, HahnSeries.single_mul_single]; norm_num
  have hW' : P = (P - s2) * (P - HahnSeries.C c * s2) := by
    have := congrArg (HahnSeries.ofPowerSeries ℤ R) (legendreInverseUnit_equation c)
    rw [map_mul, map_sub, map_sub, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C] at this
    exact this
  simp only [LegendreYSeries, LegendreXSeries]
  rw [← hP]
  linear_combination P ^ 2 * hs3 + A ^ 3 * P * hW' +
    A * P * (-(1 + HahnSeries.C c) * A * P + HahnSeries.C c * (A * s2 + 1)) * hs1

theorem coeff_legendreX (n : ℤ) : (LegendreXSeries c).coeff n =
    (HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c)).coeff (n + 2) := by
  rw [LegendreXSeries, laurent_coeff_single_mul, one_mul, sub_neg_eq_add]

theorem coeff_legendreY (n : ℤ) : (LegendreYSeries c).coeff n = -(LegendreXSeries c).coeff (n + 1) := by
  rw [LegendreYSeries, HahnSeries.coeff_neg, laurent_coeff_single_mul, one_mul, coeff_legendreX, sub_neg_eq_add]
  ring_nf

theorem coeff_legendreX_neg_two : (LegendreXSeries c).coeff (-2) = 1 := by
  rw [coeff_legendreX, show (-2 : ℤ) + 2 = ((0 : ℕ) : ℤ) by norm_num, coeff_ofPowerSeries_natCast, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_legendreInverseUnit]

theorem coeff_legendreX_of_lt_neg_two {n : ℤ} (hn : n < -2) : (LegendreXSeries c).coeff n = 0 := by
  rw [coeff_legendreX, coeff_ofPowerSeries_of_neg _ (by omega)]

theorem coeff_legendreX_of_odd [IsDomain R] [CharZero R] {n : ℤ} (hn : Odd n) : (LegendreXSeries c).coeff n = 0 := by
  rw [coeff_legendreX]
  rcases lt_or_ge (n + 2) 0 with h | h
  · exact coeff_ofPowerSeries_of_neg _ h
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
    rw [hm, coeff_ofPowerSeries_natCast]
    apply isEven_legendreInverseUnit c
    have : Odd ((m : ℕ) : ℤ) := by rw [← hm]; exact hn.add_even even_two
    exact_mod_cast this

theorem coeff_legendreY_of_even [IsDomain R] [CharZero R] {n : ℤ} (hn : Even n) : (LegendreYSeries c).coeff n = 0 := by
  rw [coeff_legendreY, coeff_legendreX_of_odd c (hn.add_odd odd_one), neg_zero]

end G0C
end PadicSections.G.LocalCurveModels
