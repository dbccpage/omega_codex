import Mathlib
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem formal_logarithm_one_sub_coeff {A F : Type} [CommRing A] [Field F] [CharZero F] (c : F →+* A) (P : PowerSeries A)
    (hP : PowerSeries.constantCoeff P = 0) (n : ℕ) :
    c ((n + 1 : ℕ) : F)⁻¹ * PowerSeries.coeff n (PowerSeries.derivative (R := A) (1 - P) * Ring.inverse (1 - P)) =
      ∑ m ∈ Finset.range (n + 1), -c ((m + 1 : ℕ) : F)⁻¹ * PowerSeries.coeff (n + 1) (P ^ (m + 1)) := by
  have hX : PowerSeries.X ∣ P := PowerSeries.X_dvd_iff.mpr hP
  have hu : IsUnit (1 - P) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hP]
  have hEi : (1 - P) * Ring.inverse (1 - P) = 1 := Ring.mul_inverse_cancel _ hu
  have hcm : ∀ m : ℕ, c ((m + 1 : ℕ) : F)⁻¹ * ((m + 1 : ℕ) : A) = 1 := fun m => by
    rw [← map_natCast c, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one]
  set D := PowerSeries.derivative (R := A) with hD
  set Lc : PowerSeries A := ∑ m ∈ Finset.range (n + 1), PowerSeries.C (-c ((m + 1 : ℕ) : F)⁻¹) * P ^ (m + 1) with hLc
  have hdL : D Lc = -((∑ m ∈ Finset.range (n + 1), P ^ m) * D P) := by
    rw [hLc, map_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Derivation.leibniz, hD, PowerSeries.derivative_C, smul_zero, add_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_neg]
    have h1 : PowerSeries.C (c ((m + 1 : ℕ) : F)⁻¹) * ((m + 1 : ℕ) : PowerSeries A) = 1 := by
      rw [← map_natCast (PowerSeries.C (R := A)), ← map_mul, hcm, map_one]
    linear_combination (-(P ^ m * PowerSeries.derivative (R := A) P)) * h1
  have hgeom : (∑ m ∈ Finset.range (n + 1), P ^ m) * (1 - P) = 1 - P ^ (n + 1) := geom_sum_mul_neg P (n + 1)
  have hdE : D (1 - P) = -D P := by rw [map_sub, Derivation.map_one_eq_zero, zero_sub]
  have h2 : D Lc * (1 - P) = D (1 - P) + D P * P ^ (n + 1) := by
    rw [hdL, hdE]; linear_combination (-(D P)) * hgeom
  have h3 : D (1 - P) * Ring.inverse (1 - P) = D Lc - D P * P ^ (n + 1) * Ring.inverse (1 - P) := by
    have : D Lc = D Lc * ((1 - P) * Ring.inverse (1 - P)) := by rw [hEi, mul_one]
    rw [this, ← mul_assoc, h2]; ring
  have h4 : PowerSeries.coeff n (D P * P ^ (n + 1) * Ring.inverse (1 - P)) = 0 := by
    have hd : PowerSeries.X ^ (n + 1) ∣ D P * P ^ (n + 1) * Ring.inverse (1 - P) :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hX _) _) _
    exact (PowerSeries.X_pow_dvd_iff.mp hd) n (Nat.lt_succ_self n)
  rw [h3, map_sub, h4, sub_zero, hD, PowerSeries.coeff_derivative, hLc, map_sum, Finset.sum_mul]
  simp only [PowerSeries.coeff_C_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := hcm n
  push_cast at this ⊢
  linear_combination (-c ((m : F) + 1)⁻¹ * PowerSeries.coeff (n + 1) (P ^ (m + 1))) * this
end PadicSections.G.LocalCurveModels
