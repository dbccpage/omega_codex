import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.GeometricSums
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

theorem two_le_nm₃ {B : Base} (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : 2 ≤ nm p :=
  (((ArtinGalois.MeanValueTheory.basicEstimates_holds).1.1 B.toPlaces hB).1 p).2.2.2

theorem blk_spec {B : Base} (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) :
    (2 : ℝ) ^ (Nat.log 2 (nm p - 1)) < nm p ∧ (nm p : ℝ) ≤ 2 ^ (Nat.log 2 (nm p - 1) + 1) := by
  have h2 := two_le_nm₃ hB p
  have hne : nm p - 1 ≠ 0 := by omega
  have a1 := Nat.pow_log_le_self 2 hne
  have a2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (nm p - 1)
  constructor
  · have : 2 ^ Nat.log 2 (nm p - 1) < nm p := by omega
    exact_mod_cast this
  · have : nm p ≤ 2 ^ (Nat.log 2 (nm p - 1) + 1) := by omega
    exact_mod_cast this

theorem sq_rpow_half (X : ℝ) (hX : 0 ≤ X) (A : ℕ) : (X ^ ((A : ℝ) / 2)) ^ 2 = X ^ A := by
  rw [← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX, ← Real.rpow_natCast]
  congr 1; push_cast; ring


theorem weight_le (θ C : ℝ) (hθ : 0 < θ) (hC : 0 ≤ C) (j : ℕ) (t : ℝ) (ht : (2 : ℝ) ^ j < t) :
    (2 : ℝ) ^ ((j : ℝ) * (θ / 4)) * (1 + C * ((2 : ℝ) ^ (j + 1) * 2 ^ (j + 1)) ^ (θ / 4 + θ / 8)) ≤
      (1 + C * (2 : ℝ) ^ (3 * θ / 4)) * t ^ θ := by
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have hjt : (2 : ℝ) ^ ((j : ℝ) * θ) ≤ t ^ θ := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) ht.le hθ.le
  have hL : ((2 : ℝ) ^ (j + 1) * 2 ^ (j + 1)) ^ (θ / 4 + θ / 8) = (2 : ℝ) ^ (((j : ℝ) + 1) * (3 * θ / 4)) := by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have h1 : (2 : ℝ) ^ ((j : ℝ) * (θ / 4)) ≤ (2 : ℝ) ^ ((j : ℝ) * θ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2 : (2 : ℝ) ^ ((j : ℝ) * (θ / 4)) * (2 : ℝ) ^ (((j : ℝ) + 1) * (3 * θ / 4)) =
      (2 : ℝ) ^ (3 * θ / 4) * (2 : ℝ) ^ ((j : ℝ) * θ) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hL, mul_add, mul_one, mul_left_comm, h2]
  have h3 : 0 ≤ (2 : ℝ) ^ (3 * θ / 4) := by positivity
  have h4 : 0 ≤ C * (2 : ℝ) ^ (3 * θ / 4) := mul_nonneg hC h3
  nlinarith [mul_le_mul_of_nonneg_left hjt h4]

end ArtinGaloisProofs.TraceWeightEstimate
