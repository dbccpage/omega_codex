import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.SubmultiplicativityStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.UltrametricBound

open MvPolynomial Filter Topology
open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem shiftedWittValuationTerm_zero_val (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n k : ℕ) : shiftedWittValuationTerm p v n k 0 = 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [shiftedWittValuationTerm, map_zero]
  rw [NNReal.zero_rpow (Real.rpow_pos_of_pos hp0 _).ne', mul_zero]

theorem shiftedWittValuationTerm_sum_bound {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n : ℕ) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → WittVector p L) (m : ℕ) :
    ∃ q ∈ s, ∃ k ≤ m, shiftedWittValuationTerm p v n m ((∑ q ∈ s, f q).coeff m) ≤
      ((p : ℝ≥0) ^ (m - k))⁻¹ * shiftedWittValuationTerm p v n k ((f q).coeff k) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing m with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, m, le_rfl, ?_⟩
    simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    obtain ⟨i, hi, h⟩ := shiftedWittValuationTerm_add v n m (f a) (∑ q ∈ s, f q)
    rcases le_total (shiftedWittValuationTerm p v n i ((f a).coeff i)) (shiftedWittValuationTerm p v n i ((∑ q ∈ s, f q).coeff i))
      with hle | hle
    · obtain ⟨q, hq, k, hk, h2⟩ := ih i
      refine ⟨q, Finset.mem_cons.2 (Or.inr hq), k, hk.trans hi, ?_⟩
      rw [max_eq_right hle] at h
      calc _ ≤ _ := h
        _ ≤ ((p : ℝ≥0) ^ (m - i))⁻¹ * (((p : ℝ≥0) ^ (i - k))⁻¹ * shiftedWittValuationTerm p v n k ((f q).coeff k)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((p : ℝ≥0) ^ (m - k))⁻¹ * shiftedWittValuationTerm p v n k ((f q).coeff k) := by
          rw [← mul_assoc, ← mul_inv, ← pow_add]
          congr 3; omega
    · refine ⟨a, Finset.mem_cons_self a s, i, hi, ?_⟩
      rw [max_eq_left hle] at h; exact h

theorem psi_pow (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (i : ℕ) (c : L) : (((frobeniusEquiv L p).symm ^ i) c) ^ (p ^ i) = c := by
  induction i generalizing c with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    change (((frobeniusEquiv L p).symm ^ i) ((frobeniusEquiv L p).symm c)) ^ (p ^ (i + 1)) = c
    rw [pow_succ, pow_mul, ih, ← frobeniusEquiv_def]
    exact RingEquiv.apply_symm_apply _ c

theorem rpow_exp_id (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    ((p ^ k : ℕ) : ℝ) * (p : ℝ) ^ (-((k : ℝ) + n + 2)) = (p : ℝ) ^ (-((n : ℝ) + 2)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_add hp0]
  congr 1; ring

theorem shiftedWittValuationTerm_root {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) (n i : ℕ) (c : L) :
    shiftedWittValuationTerm p v n i c = ((p : ℝ≥0) ^ i)⁻¹ *
      v (((frobeniusEquiv L p).symm ^ i) c) ^ ((p : ℝ) ^ (-((n : ℝ) + 2))) := by
  have hc : v c = v (((frobeniusEquiv L p).symm ^ i) c) ^ (p ^ i) := by
    rw [← map_pow, psi_pow]
  unfold shiftedWittValuationTerm
  rw [hc, ← NNReal.rpow_natCast (v (((frobeniusEquiv L p).symm ^ i) c)) (p ^ i), ← NNReal.rpow_mul,
    rpow_exp_id]

theorem shiftedWittValuationTerm_teich_same {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (v : Valuation L ℝ≥0) (n l : ℕ) (c : L) :
    shiftedWittValuationTerm p v n l ((WittVector.teichmuller p c * (p : WittVector p L) ^ l).coeff l) =
      ((p : ℝ≥0) ^ l)⁻¹ * v c ^ ((p : ℝ) ^ (-((n : ℝ) + 2))) := by
  rw [WittVector.teichmuller_mul_pow_coeff]
  unfold shiftedWittValuationTerm
  rw [map_pow, ← NNReal.rpow_natCast (v c) (p ^ l), ← NNReal.rpow_mul, rpow_exp_id]

theorem shiftedWittValuationTerm_teich_ne {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (v : Valuation L ℝ≥0) (n l k : ℕ) (hkl : k ≠ l) (c : L) :
    shiftedWittValuationTerm p v n k ((WittVector.teichmuller p c * (p : WittVector p L) ^ l).coeff k) = 0 := by
  rw [WittVector.teichmuller_mul_pow_coeff_of_ne _ hkl, shiftedWittValuationTerm_zero_val]

theorem coeff_eq_of_dvd {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] {z z' : WittVector p L} {m : ℕ}
    (h : (p : WittVector p L) ^ (m + 1) ∣ z - z') : z.coeff m = z'.coeff m := by
  have h1 := (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero (z - z') (m + 1)).1
    (Ideal.mem_span_singleton.2 h)
  exact (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 h1) m (Nat.lt_succ_self m)

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
