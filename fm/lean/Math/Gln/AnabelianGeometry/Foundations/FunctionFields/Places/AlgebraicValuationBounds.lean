import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.RationalValuationBounds

open Polynomial

namespace PadicSections
namespace H

variable {E : Type} [Field E] (O : ValuationSubring E)

theorem exists_other_term_valuation_ge [CharZero E] (w : E) (hw : w ≠ 0) (P : ℤ[X]) (hP : aeval w P = 0) (j : ℕ)
    (hj : P.coeff j ≠ 0) : ∃ i ∈ P.support, i ≠ j ∧
      O.valuation (P.coeff j : E) * O.valuation w ^ j ≤ O.valuation (P.coeff i : E) * O.valuation w ^ i := by
  classical
  by_contra h
  push Not at h
  have hs : aeval w P = ∑ i ∈ P.support, (P.coeff i : E) * w ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    simp only [eq_intCast]
  have hv := Valuation.map_sum_eq_of_lt O.valuation (s := P.support)
    (f := fun i => (P.coeff i : E) * w ^ i) (j := j) (Polynomial.mem_support_iff.2 hj) (by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      simp only [map_mul, map_pow]
      exact h i hi.1 hi.2)
  rw [← hs, hP, map_zero, map_mul, map_pow] at hv
  exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hj))
    (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hw))) hv.symm

theorem exists_prime_pow_le_valuation_of_isAlgebraic [CharZero E] (p : ℕ) (hp : p.Prime) (hv : O.valuation (p : E) < 1) (x : E)
    (halg : IsAlgebraic ℤ x) (hx0 : x ≠ 0) (hx1 : O.valuation x ≤ 1) :
    ∃ k : ℕ, O.valuation (p : E) ^ k ≤ O.valuation x := by
  obtain ⟨P, hP0, hPx⟩ := halg
  have hcj : P.coeff P.natTrailingDegree ≠ 0 := mt trailingCoeff_eq_zero.1 hP0
  obtain ⟨i, hi, hij, hle⟩ := exists_other_term_valuation_ge O x hx0 P hPx _ hcj
  have hji : P.natTrailingDegree < i :=
    lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp i hi) (Ne.symm hij)
  obtain ⟨k, hk⟩ := int_ge O p hp hv _ hcj
  refine ⟨k, hk.trans ?_⟩
  have hxne : O.valuation x ^ P.natTrailingDegree ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx0)
  apply value_le_of_mul_le_mul_right hxne
  calc O.valuation (P.coeff P.natTrailingDegree : E) * O.valuation x ^ P.natTrailingDegree
      ≤ O.valuation (P.coeff i : E) * O.valuation x ^ i := hle
    _ ≤ O.valuation x ^ i := mul_le_of_le_one_left' (valuation_intCast_le_one₃ O _)
    _ ≤ O.valuation x ^ (P.natTrailingDegree + 1) := pow_le_pow_right_of_le_one' hx1 hji
    _ = O.valuation x * O.valuation x ^ P.natTrailingDegree := by rw [pow_succ, mul_comm]

theorem exists_valuation_pow_le_prime_of_isAlgebraic [CharZero E] (p : ℕ) (hp : p.Prime) (hv : O.valuation (p : E) < 1) (y : E)
    (halg : IsAlgebraic ℤ y) (hy0 : y ≠ 0) (hy1 : O.valuation y < 1) :
    ∃ m : ℕ, 0 < m ∧ O.valuation y ^ m ≤ O.valuation (p : E) := by
  classical
  obtain ⟨P0, hP0, hPy0⟩ := halg
  set P := P0.primPart with hPdef
  have hc : (P0.content : E) ≠ 0 := Int.cast_ne_zero.2 (mt content_eq_zero_iff.1 hP0)
  have hP : aeval y P = 0 := by
    have h1 := congrArg (aeval y) (eq_C_content_mul_primPart P0)
    rw [hPy0, map_mul, aeval_C, eq_intCast] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hc
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hex : ∃ j, ¬ (p : ℤ) ∣ P.coeff j := by
    by_contra h
    push Not at h
    exact hpz.not_isUnit (isPrimitive_primPart P0 _ ((C_dvd_iff_dvd_coeff _ _).2 h))
  set j := Nat.find hex with hjdef
  have hj : ¬ (p : ℤ) ∣ P.coeff j := Nat.find_spec hex
  have hlt : ∀ i < j, (p : ℤ) ∣ P.coeff i := fun i hi => by
    by_contra h'
    exact Nat.find_min hex hi h'
  have hcj : P.coeff j ≠ 0 := fun h0 => hj (h0 ▸ dvd_zero _)
  obtain ⟨i, -, hij, hle⟩ := exists_other_term_valuation_ge O y hy0 P hP j hcj
  rw [valuation_intCast_eq_one_of_not_dvd O p hp hv _ hj, one_mul] at hle
  have hyne : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  rcases lt_or_gt_of_ne hij with hij | hij
  · refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    obtain ⟨t, ht⟩ := hlt i hij
    have hci : O.valuation (P.coeff i : E) ≤ O.valuation (p : E) := by
      rw [ht]; push_cast; rw [map_mul]
      exact mul_le_of_le_one_right' (valuation_intCast_le_one₃ O t)
    apply value_le_of_mul_le_mul_right (pow_ne_zero i hyne)
    rw [← pow_add, Nat.sub_add_cancel hij.le]
    exact hle.trans (mul_le_mul_left hci _)
  · exfalso
    have h2 : O.valuation y ^ i < O.valuation y ^ j := by
      rw [← Nat.add_sub_cancel' hij.le, pow_add]
      exact value_mul_lt_of_lt_one (pow_ne_zero _ hyne) (algebraicValuation_pow_lt hy1 _ (Nat.sub_pos_of_lt hij))
    exact absurd (hle.trans (mul_le_of_le_one_left' (valuation_intCast_le_one₃ O _))) (not_le.2 h2)

theorem isAlgClosed_residueField_valuationSubring₆ [IsAlgClosed E] : IsAlgClosed (IsLocalRing.ResidueField O) := by
  apply IsAlgClosed.of_exists_root
  intro f hf hirr
  have hl : f ∈ Polynomial.lifts (IsLocalRing.residue O) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact IsLocalRing.residue_surjective _
  obtain ⟨g, hgf, hgd, hgm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hf
  have hfd : 0 < f.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
  have hdeg : (g.map (algebraMap O E)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hgm.map _).ne_zero, hgm.natDegree_map, hgd]
    exact_mod_cast hfd.ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (g.map (algebraMap O E)) hdeg
  have hai : IsIntegral O a := ⟨g, hgm, by rw [← eval_map]; exact ha⟩
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hai
  have h0 : eval b g = 0 := by
    apply IsFractionRing.injective O E
    rw [map_zero, ← eval₂_hom, ← eval_map, hb]
    exact ha
  refine ⟨IsLocalRing.residue O b, ?_⟩
  rw [← hgf, eval_map, eval₂_hom, h0, map_zero]

end H
end PadicSections
