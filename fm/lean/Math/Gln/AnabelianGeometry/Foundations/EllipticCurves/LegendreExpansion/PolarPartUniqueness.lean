import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.NormalForm
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section G0N
variable {R : Type} [CommRing R] (c : R)

theorem single_mul_mul_single_mul (a b : ℤ) (P Q : LaurentSeries R) :
    (HahnSeries.single a (1 : R) * P) * (HahnSeries.single b 1 * Q) = HahnSeries.single (a + b) 1 * (P * Q) := by
  rw [mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul]

theorem legendreX_pow_eq (k : ℕ) : LegendreXSeries c ^ k =
    HahnSeries.single (-(2 * k : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, LegendreXSeries, single_mul_mul_single_mul, pow_succ, map_mul]
    congr 2; push_cast; ring_nf

theorem legendreX_pow_mul_legendreY_eq (k : ℕ) : LegendreXSeries c ^ k * LegendreYSeries c =
    -(HahnSeries.single (-(2 * k + 3 : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c ^ (k + 1))) := by
  rw [legendreX_pow_eq, LegendreYSeries, mul_neg, single_mul_mul_single_mul, pow_succ, map_mul]
  congr 3; ring_nf

theorem coeff_legendreX_pow (k : ℕ) (n : ℤ) : (LegendreXSeries c ^ k).coeff n =
    (HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c ^ k)).coeff (n + 2 * k) := by
  rw [legendreX_pow_eq, laurent_coeff_single_mul, one_mul, sub_neg_eq_add]

theorem coeff_legendreX_pow_mul_legendreY (k : ℕ) (n : ℤ) : (LegendreXSeries c ^ k * LegendreYSeries c).coeff n =
    -(HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c ^ (k + 1))).coeff (n + (2 * k + 3)) := by
  rw [legendreX_pow_mul_legendreY_eq, HahnSeries.coeff_neg, laurent_coeff_single_mul, one_mul, sub_neg_eq_add]

theorem coeff_zero_legendreInverseUnit_pow (k : ℕ) : (HahnSeries.ofPowerSeries ℤ R (LegendreInverseUnitSeries c ^ k)).coeff 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, coeff_ofPowerSeries_natCast, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_legendreInverseUnit, one_pow]

theorem laurent_coeff_finset_sum (s : Finset ℕ) (f : ℕ → LaurentSeries R) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

theorem coeff_eq_sum_range_coeff_mul (P : Polynomial R) (g : LaurentSeries R) (n : ℤ) :
    (Polynomial.aeval (LegendreXSeries c) P * g).coeff n =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (LegendreXSeries c ^ i * g).coeff n := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
  simp only [Algebra.smul_def]
  rw [laurent_coeff_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, laurent_algebraMap_eq_C, laurent_C_eq_single, laurent_coeff_single_mul, sub_zero]

theorem leading_coeff_aeval_legendreX (P : Polynomial R) :
    (∀ n < -(2 * P.natDegree : ℤ), (Polynomial.aeval (LegendreXSeries c) P).coeff n = 0) ∧
      (Polynomial.aeval (LegendreXSeries c) P).coeff (-(2 * P.natDegree : ℤ)) = P.leadingCoeff := by
  have e := fun n => coeff_eq_sum_range_coeff_mul c P 1 n
  simp only [mul_one] at e
  constructor
  · intro n hn
    rw [e]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_legendreX_pow, coeff_ofPowerSeries_of_neg _ (by omega), mul_zero]
  · rw [e, Finset.sum_eq_single P.natDegree]
    · rw [coeff_legendreX_pow, show -(2 * P.natDegree : ℤ) + 2 * P.natDegree = 0 by ring, coeff_zero_legendreInverseUnit_pow, mul_one]; rfl
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [coeff_legendreX_pow, coeff_ofPowerSeries_of_neg _ (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

theorem leading_coeff_aeval_legendreX_mul_legendreY (Q : Polynomial R) :
    (∀ n < -(2 * Q.natDegree + 3 : ℤ), (Polynomial.aeval (LegendreXSeries c) Q * LegendreYSeries c).coeff n = 0) ∧
      (Polynomial.aeval (LegendreXSeries c) Q * LegendreYSeries c).coeff (-(2 * Q.natDegree + 3 : ℤ)) = -Q.leadingCoeff := by
  have e := fun n => coeff_eq_sum_range_coeff_mul c Q (LegendreYSeries c) n
  constructor
  · intro n hn
    rw [e]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_legendreX_pow_mul_legendreY, coeff_ofPowerSeries_of_neg _ (by omega), neg_zero, mul_zero]
  · rw [e, Finset.sum_eq_single Q.natDegree]
    · rw [coeff_legendreX_pow_mul_legendreY, show -(2 * Q.natDegree + 3 : ℤ) + (2 * Q.natDegree + 3) = 0 by ring, coeff_zero_legendreInverseUnit_pow, mul_neg,
        mul_one]; rfl
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [coeff_legendreX_pow_mul_legendreY, coeff_ofPowerSeries_of_neg _ (by omega), neg_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

variable [IsDomain R] [CharZero R]

theorem isEvenLaurent_legendreX : IsEvenLaurentSeries (LegendreXSeries c) := fun n hn => coeff_legendreX_of_odd c hn
theorem isOddLaurent_legendreY : IsOddLaurentSeries (LegendreYSeries c) := fun n hn => coeff_legendreY_of_even c hn

theorem normalForm_const_of_polarPart_eq_zero (P Q : Polynomial R)
    (h : ∀ n ≤ (-2 : ℤ), (Polynomial.aeval (LegendreXSeries c) P + Polynomial.aeval (LegendreXSeries c) Q * LegendreYSeries c).coeff n = 0) :
    Q = 0 ∧ P = Polynomial.C (P.coeff 0) := by
  have hPE := isEvenLaurent_aeval (isEvenLaurent_legendreX c) P
  have hQO := isOddLaurent_even_mul_odd (isEvenLaurent_aeval (isEvenLaurent_legendreX c) Q) (isOddLaurent_legendreY c)
  have hQ : Q = 0 := by
    by_contra hQ
    have h1 := h (-(2 * Q.natDegree + 3 : ℤ)) (by omega)
    rw [HahnSeries.coeff_add, hPE _ (by exact ⟨-(Q.natDegree : ℤ) - 2, by ring⟩), zero_add, (leading_coeff_aeval_legendreX_mul_legendreY c Q).2,
      neg_eq_zero, Polynomial.leadingCoeff_eq_zero] at h1
    exact hQ h1
  refine ⟨hQ, ?_⟩
  apply Polynomial.eq_C_of_natDegree_eq_zero
  by_contra hd
  have h1 := h (-(2 * P.natDegree : ℤ)) (by omega)
  rw [HahnSeries.coeff_add, hQO _ (by exact ⟨-(P.natDegree : ℤ), by ring⟩), add_zero, (leading_coeff_aeval_legendreX c P).2,
    Polynomial.leadingCoeff_eq_zero] at h1
  rw [h1, Polynomial.natDegree_zero] at hd
  exact hd rfl

theorem eq_zero_of_polarPart_eq_zero_of_mem_coordinateRing {g : LaurentSeries R} (hg : g ∈ LegendreCoordinateRing c) (h : ∀ n ≤ (-2 : ℤ), g.coeff n = 0)
    (h0 : g.coeff 0 = 0) : g = 0 := by
  obtain ⟨P, Q, rfl⟩ := exists_normalForm_of_mem_coordinateRing c hg
  obtain ⟨hQ, hP⟩ := normalForm_const_of_polarPart_eq_zero c P Q h
  rw [hQ, hP] at h0 ⊢
  simp only [map_zero, zero_mul, add_zero, Polynomial.aeval_C] at h0 ⊢
  rw [laurent_algebraMap_eq_C, laurent_C_eq_single, HahnSeries.coeff_single, if_pos rfl] at h0
  rw [h0, map_zero]

end G0N
end PadicSections.G.LocalCurveModels
