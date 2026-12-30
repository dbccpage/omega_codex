import Mathlib

open Polynomial Finset
noncomputable section
namespace MumfordTateTateForms.LG.Ke
variable {O S : Type} [CommRing O] [BinomialRing O] [CommRing S]
def bz (h : O) (n k : ℕ) : O := Ring.choose (-(n : O) - h) k
theorem binomialTerm_zero (h : O) (n) : bz h n 0 = 1 := Ring.choose_zero_right _
theorem binomial_succ_pascal (h : O) (n k) : bz h n (k + 1) = bz h (n + 1) k + bz h (n + 1) (k + 1) := by
  unfold bz; rw [← Ring.choose_succ_succ]; congr 1; push_cast; ring
theorem succ_mul_binomialTerm_succ (h : O) (n k : ℕ) : (k + 1) * bz h n (k + 1) = (-n - h) * bz h (n + 1) k := by
  have := Ring.choose_smul_choose (-(n : O) - h) (n := k + 1) (k := 1) (by omega)
  simp only [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.add_sub_cancel] at this
  unfold bz; push_cast at *; rw [this]; congr 2; ring
theorem succ_mul_binomial_succ (h : O) (n k : ℕ) : (k + 1) * bz h n (k + 1) = (-n - h - k) * bz h n k := by
  have := Ring.choose_smul_choose (-(n : O) - h) (n := k + 1) (k := k) (by omega)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul] at this
  unfold bz; push_cast at *; rw [this]; ring

variable (φ : O →+* S) {h : O} (hh : 2 * h = 1) {N : ℕ} {π : S} (hN : π ^ N = 0)
variable (h N) in
def truncatedBinomialSeries (n : ℕ) (u : S) : S := ∑ k ∈ range N, φ (bz h n k) * u ^ k
include hh hN
theorem truncatedBinomialSeries_sq_mul (n) {u : S} (hu : π ∣ u) : truncatedBinomialSeries φ h N n u ^ 2 * (1 + u) ^ (2 * n + 1) = 1 := by
  have u0 : u ^ N = 0 := by obtain ⟨v, rfl⟩ := hu; rw [mul_pow, hN, zero_mul]
  set B := PowerSeries.binomialSeries O (-(n : O) - h) with hB
  have e : B ^ 2 * (1 + PowerSeries.X) ^ (2 * n + 1) = 1 := by
    rw [← PowerSeries.binomialSeries_nat (R := O), sq, ← PowerSeries.binomialSeries_add, ← PowerSeries.binomialSeries_add,
      ← PowerSeries.binomialSeries_zero (R := O)]
    congr 1; push_cast; linear_combination -hh
  have d : (PowerSeries.X : PowerSeries O) ^ N ∣ (B.trunc N : PowerSeries O) - B := by
    rw [PowerSeries.X_pow_dvd_iff]; intro m hm; simp [PowerSeries.coeff_trunc, hm]
  have d2 : (X : O[X]) ^ N ∣ B.trunc N ^ 2 * (1 + X) ^ (2 * n + 1) - 1 := by
    rw [X_pow_dvd_iff]; intro m hm
    rw [← Polynomial.coeff_coe]; revert m
    rw [← PowerSeries.X_pow_dvd_iff]
    rw [← coeToPowerSeries.ringHom_apply, map_sub, map_mul, map_pow, map_pow, map_add, map_one]
    simp only [coeToPowerSeries.ringHom_apply, coe_X]
    clear_value B; clear hB hu hN hh u0
    generalize (B.trunc N : PowerSeries O) = T at *
    obtain ⟨c, hc⟩ := d
    exact ⟨c * ((T + B) * (1 + PowerSeries.X) ^ (2 * n + 1)), by linear_combination e + ((T + B) * (1 + PowerSeries.X) ^ (2 * n + 1)) * hc⟩
  have := map_dvd (eval₂RingHom φ u) d2
  simp only [map_pow, map_sub, map_mul, map_add, map_one, coe_eval₂RingHom, eval₂_X, u0, zero_dvd_iff, sub_eq_zero,
    PowerSeries.eval₂_trunc_eq_sum_range] at this
  simpa [hB, truncatedBinomialSeries, bz] using this
omit hh in
theorem dvd_truncatedBinomialSeries_sub_one (n) {u : S} (hu : π ∣ u) : π ∣ truncatedBinomialSeries φ h N n u - 1 := by
  rcases N with _ | N
  · exact ⟨0, by linear_combination (truncatedBinomialSeries φ h 0 n u - 1) * hN⟩
  · rw [truncatedBinomialSeries, sum_range_succ', binomialTerm_zero, map_one, pow_zero, one_mul, add_sub_cancel_right]
    exact dvd_sum fun k _ => (dvd_pow hu (by omega)).mul_left _
omit [BinomialRing O] in
include φ in
theorem sq_uniq {w w' c : S} (a : π ∣ w - 1) (a' : π ∣ w' - 1) (e : w ^ 2 * c = 1) (e' : w' ^ 2 * c = 1) : w = w' := by
  obtain ⟨v, hv⟩ := a.add a'
  have h2 : 2 * φ h = 1 := by simpa [map_ofNat] using congrArg φ hh
  have u : IsUnit (1 + π * (v * φ h)) := IsNilpotent.isUnit_one_add ⟨N, by rw [mul_pow, hN, zero_mul]⟩
  have : (1 + π * (v * φ h)) * (w - w') = 0 := by
    linear_combination (w' - w) * h2 + φ h * (w' - w) * hv + φ h * w' ^ 2 * e - φ h * w ^ 2 * e'
  exact sub_eq_zero.1 (u.mul_right_eq_zero.1 this)
omit hh hN in
theorem dvd_pow_sub_one_of_dvd_sub_one {w : S} (a : π ∣ w - 1) (n) : π ∣ w ^ n - 1 := a.trans (sub_one_dvd_pow_sub_one w n)
omit hh hN in
theorem dvd_mul_sub_one_of_dvd_sub_one {w v : S} (a : π ∣ w - 1) (b : π ∣ v - 1) : π ∣ w * v - 1 := by
  convert (a.mul_right v).add b using 1; ring
theorem binomialSeries_eq_pow_odd (n) {u : S} (hu : π ∣ u) : truncatedBinomialSeries φ h N n u = truncatedBinomialSeries φ h N 0 u ^ (2 * n + 1) := by
  refine sq_uniq φ hh hN (dvd_truncatedBinomialSeries_sub_one φ hN n hu) (dvd_pow_sub_one_of_dvd_sub_one (dvd_truncatedBinomialSeries_sub_one φ hN 0 hu) _) (truncatedBinomialSeries_sq_mul φ hh hN n hu) ?_
  have := truncatedBinomialSeries_sq_mul φ hh hN 0 hu
  rw [← pow_mul, mul_comm _ 2, pow_mul, ← mul_pow, show _ * (1 + u) = 1 by simpa using this, one_pow]

theorem truncatedBinomialSeries_double_sum (m : ℕ) {P Q E Q' E' z : S} (hz : Q * z = 1) (hE : π ∣ E) (hE' : π ∣ E') (hF : π ∣ Q' - Q ^ (2 * m + 1))
    (hF' : π ∣ Q' + E' - (Q + E) ^ (2 * m + 1)) :
    ∑ k ∈ range N, ∑ j ∈ range N, φ (bz h 0 k * bz h ((2 * m + 1) * k + m) j) *
      (P * (Q' + E' - (Q + E) ^ (2 * m + 1)) ^ k * E ^ j) * z ^ ((2 * m + 1) * k + m + j) =
    ∑ j ∈ range N, ∑ k ∈ range N, φ (bz h 0 j * bz h j k) *
      (P * E' ^ j * (Q' - Q ^ (2 * m + 1)) ^ k) * z ^ ((2 * m + 1) * (j + k) + m) := by
  set q := 2 * m + 1 with hq
  have a1 := hE.mul_right z
  have a2 := hF.mul_right (z ^ q)
  set w := truncatedBinomialSeries φ h N 0 (E * z) with hw
  set v := truncatedBinomialSeries φ h N 0 ((Q' - Q ^ q) * z ^ q) with hv
  have a3 := hF'.mul_right (z ^ q * (w ^ q) ^ 2)
  have a4 := hE'.mul_right (z ^ q * v ^ 2)
  have b1 : (Q + E) ^ q * (z ^ q * (w ^ q) ^ 2) = 1 := by
    rw [← pow_mul, mul_comm q, pow_mul, ← mul_pow, ← mul_pow,
      show (Q + E) * (z * w ^ 2) = 1 by linear_combination truncatedBinomialSeries_sq_mul φ hh hN 0 a1 + w ^ 2 * hz, one_pow]
  have b2 : Q ^ q * z ^ q = 1 := by rw [← mul_pow, hz, one_pow]
  have b3 : v ^ 2 * (Q' * z ^ q) = 1 := by linear_combination truncatedBinomialSeries_sq_mul φ hh hN 0 a2 + v ^ 2 * b2
  have key := sq_uniq φ hh hN (dvd_mul_sub_one_of_dvd_sub_one (dvd_pow_sub_one_of_dvd_sub_one (dvd_truncatedBinomialSeries_sub_one φ hN 0 a1) q) (dvd_truncatedBinomialSeries_sub_one φ (h := h) hN 0 a3))
    (dvd_mul_sub_one_of_dvd_sub_one (dvd_truncatedBinomialSeries_sub_one φ hN 0 a2) (dvd_truncatedBinomialSeries_sub_one φ (h := h) hN 0 a4)) (c := z ^ q * (Q' + E'))
    (by have := truncatedBinomialSeries_sq_mul φ hh hN 0 a3; rw [← hw]; generalize truncatedBinomialSeries φ h N 0 (_ * (z ^ q * _)) = y at *
        linear_combination this + y ^ 2 * b1)
    (by have := truncatedBinomialSeries_sq_mul φ hh hN 0 a4; rw [← hv]; generalize truncatedBinomialSeries φ h N 0 (_ * (z ^ q * _)) = y at *
        linear_combination this + y ^ 2 * b3)
  rw [← hw, ← hv] at key
  convert congrArg (P * z ^ m * ·) key using 1
  · rw [truncatedBinomialSeries, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := binomialSeries_eq_pow_odd φ hh hN (q * k + m) a1
    rw [← hw, show 2 * (q * k + m) + 1 = q * (2 * k + 1) by rw [hq]; ring, pow_mul] at this
    trans P * z ^ m * φ (bz h 0 k) * (Q' + E' - (Q + E) ^ q) ^ k * (z ^ q) ^ k * truncatedBinomialSeries φ h N (q * k + m) (E * z)
    · rw [truncatedBinomialSeries, mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [map_mul, pow_add, pow_add, pow_mul, mul_pow]; ring
    · rw [this, mul_pow, mul_pow]; generalize w ^ q = y; ring
  · rw [truncatedBinomialSeries, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := binomialSeries_eq_pow_odd φ hh hN j a2
    rw [← hv] at this
    trans P * z ^ m * φ (bz h 0 j) * E' ^ j * (z ^ q) ^ j * truncatedBinomialSeries φ h N j ((Q' - Q ^ q) * z ^ q)
    · rw [truncatedBinomialSeries, mul_sum]; refine sum_congr rfl fun k _ => ?_
      rw [map_mul, pow_add, pow_mul, pow_add, mul_pow]; ring
    · rw [this, mul_pow, mul_pow]; ring

end MumfordTateTateForms.LG.Ke
