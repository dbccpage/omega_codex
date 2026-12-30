import Mathlib
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem valuation_algebraMap_eq_one_of_const_mem (W : ValuationSubring L) (hK : ∀ c : K, algebraMap K L c ∈ W) {c : K}
    (hc : c ≠ 0) : W.valuation (algebraMap K L c) = 1 := by
  apply le_antisymm ((W.valuation_le_one_iff _).2 (hK c))
  have h1 : W.valuation (algebraMap K L c⁻¹) ≤ 1 := (W.valuation_le_one_iff _).2 (hK _)
  rw [map_inv₀, map_inv₀] at h1
  have hne : W.valuation (algebraMap K L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h1

theorem aeval_mem_valuationSubring_of_const_mem (W : ValuationSubring L) (hK : ∀ c : K, algebraMap K L c ∈ W) {y : L}
    (hy : y ∈ W) (P : K[X]) : aeval y P ∈ W := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact W.add_mem _ _ hp hq
  | monomial n c =>
    rw [aeval_monomial]; exact W.mul_mem _ _ (hK c) (W.pow_mem hy n)

theorem valuation_aeval_eq_one_of_coeff_zero_ne₂ (W : ValuationSubring L) (hK : ∀ c : K, algebraMap K L c ∈ W) {y : L}
    (hy : W.valuation y < 1) (P : K[X]) (hP : P.coeff 0 ≠ 0) : W.valuation (aeval y P) = 1 := by
  have hyW : y ∈ W := (W.valuation_le_one_iff _).1 hy.le
  have he : aeval y P = aeval y P.divX * y + algebraMap K L (P.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add P]
    simp
  rw [he, Valuation.map_add_eq_of_lt_right, valuation_algebraMap_eq_one_of_const_mem W hK hP]
  rw [valuation_algebraMap_eq_one_of_const_mem W hK hP, map_mul]
  calc W.valuation (aeval y P.divX) * W.valuation y ≤ 1 * W.valuation y := by
        gcongr; exact (W.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_const_mem W hK hyW _)
    _ < 1 := by rw [one_mul]; exact hy

theorem valuation_aeval_eq_pow_natTrailingDegree₂ (W : ValuationSubring L) (hK : ∀ c : K, algebraMap K L c ∈ W) {y : L}
    (hy : W.valuation y < 1) (P : K[X]) (hP : P ≠ 0) :
    W.valuation (aeval y P) = W.valuation y ^ P.natTrailingDegree := by
  obtain ⟨n, hn⟩ : ∃ n, n = P.natTrailingDegree := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨P1, hP1⟩ : X ^ n ∣ P := by
    rw [X_pow_dvd_iff]; intro d hd; rw [hn] at hd; exact coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc : P1.coeff 0 ≠ 0 := by
    have h1 : P.coeff (0 + n) = P1.coeff 0 := by
      rw [hP1, mul_comm, coeff_mul_X_pow]
    rw [← h1, zero_add, hn]
    exact mt trailingCoeff_eq_zero.1 hP
  rw [hP1, map_mul, map_pow, aeval_X, map_mul, map_pow, valuation_aeval_eq_one_of_coeff_zero_ne₂ W hK hy P1 hc, mul_one]

end

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem eq_zero_of_sum_aeval_mul_pow_eq_zero (W : ValuationSubring L) (hK : ∀ c : K, algebraMap K L c ∈ W) {y π : L}
    (hπ1 : W.valuation π < 1) (hπ0 : W.valuation π ≠ 0) {m : ℕ}
    (hym : W.valuation y = W.valuation π ^ m) (s : Finset (Fin m)) (T : Fin m → K[X])
    (hs : ∑ k ∈ s, aeval y (T k) * π ^ (k : ℕ) = 0) : ∀ k ∈ s, T k = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨k0, hk0, hT0⟩ := hne
  have hm : 0 < m := Fin.pos k0
  have hyv : W.valuation y < 1 := by rw [hym]; exact pow_lt_one₀ zero_le hπ1 hm.ne'
  set s' := s.filter (fun k => T k ≠ 0) with hs'
  have hne' : s'.Nonempty := ⟨k0, Finset.mem_filter.2 ⟨hk0, hT0⟩⟩
  let e : Fin m → ℕ := fun k => m * (T k).natTrailingDegree + k
  obtain ⟨j, hj, hjmin⟩ := s'.exists_min_image e hne'
  have hval : ∀ k ∈ s', W.valuation (aeval y (T k) * π ^ (k : ℕ)) = W.valuation π ^ e k := by
    intro k hk
    rw [map_mul, valuation_aeval_eq_pow_natTrailingDegree₂ W hK hyv _ (Finset.mem_filter.1 hk).2, hym, map_pow, ← pow_mul,
      ← pow_add]
  have hsum : ∑ k ∈ s', aeval y (T k) * π ^ (k : ℕ) = 0 := by
    rw [hs', Finset.sum_filter_of_ne, hs]
    intro k _ hk h0
    apply hk; rw [h0, map_zero, zero_mul]
  have hv : W.valuation (∑ k ∈ s', aeval y (T k) * π ^ (k : ℕ)) = W.valuation π ^ e j := by
    rw [(W.valuation).map_sum_eq_of_lt hj, hval j hj]
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
    rw [hval k hk.1, hval j hj]
    apply pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hπ0) hπ1
    rcases lt_or_eq_of_le (hjmin k hk.1) with h | h
    · exact h
    · exfalso; apply hk.2
      have h1 : ((j : ℕ) + m * (T j).natTrailingDegree) % m =
          ((k : ℕ) + m * (T k).natTrailingDegree) % m := by
        rw [add_comm (j : ℕ), add_comm (k : ℕ)]; exact congrArg (· % m) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2,
        Nat.mod_eq_of_lt k.2] at h1
      exact Fin.ext h1.symm
  rw [hsum, map_zero] at hv
  exact (pow_ne_zero _ hπ0) hv.symm

theorem linearIndependent_pow_of_valuation_eq_pow (W : ValuationSubring L) (hK : ∀ c : K, algebraMap K L c ∈ W) {y π : L}
    (hy : Transcendental K y) (hπ1 : W.valuation π < 1) (hπ0 : W.valuation π ≠ 0) {m : ℕ}
    (hym : W.valuation y = W.valuation π ^ m) :
    LinearIndependent K⟮y⟯ (fun k : Fin m => π ^ (k : ℕ)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hrep : ∀ k, ∃ P R : K[X], R ≠ 0 ∧ ((g k : K⟮y⟯) : L) * aeval y R = aeval y P := by
    intro k
    obtain ⟨P, R, hPR⟩ := (mem_adjoin_simple_iff K ((g k : K⟮y⟯) : L)).1 (g k).2
    by_cases hR : aeval y R = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩; rw [hPR, hR, div_zero]; simp
    · refine ⟨P, R, fun h => hR (by rw [h, map_zero]), ?_⟩; rw [hPR, div_mul_cancel₀ _ hR]
  choose P R hR hPR using hrep
  have hRy : ∀ k, aeval y (R k) ≠ 0 := fun k h => hy ⟨R k, hR k, h⟩
  have hg' : ∑ k ∈ s, ((g k : K⟮y⟯) : L) * π ^ (k : ℕ) = 0 := by
    simpa [Algebra.smul_def] using hg
  let T : Fin m → K[X] := fun k => P k * ∏ k' ∈ s.erase k, R k'
  have hT : ∑ k ∈ s, aeval y (T k) * π ^ (k : ℕ) = 0 := by
    calc ∑ k ∈ s, aeval y (T k) * π ^ (k : ℕ)
        = ∑ k ∈ s, ((g k : K⟮y⟯) : L) * π ^ (k : ℕ) * ∏ k' ∈ s, aeval y (R k') := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          simp only [T, map_mul, map_prod]
          rw [← Finset.mul_prod_erase s (fun k => aeval y (R k)) hk, ← hPR k]; ring
      _ = 0 := by rw [← Finset.sum_mul, hg', zero_mul]
  have h0 := eq_zero_of_sum_aeval_mul_pow_eq_zero W hK hπ1 hπ0 hym s T hT i hi
  have hP0 : P i = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h (Finset.prod_ne_zero_iff.2 fun k _ => hR k)
  have hgi : ((g i : K⟮y⟯) : L) = 0 := by
    have h := hPR i; rw [hP0, map_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (hRy i)
  exact Subtype.ext hgi


theorem le_finrank_of_valuation_eq_pow (W : ValuationSubring L) (hK : ∀ c : K, algebraMap K L c ∈ W) {y π : L}
    (hy : Transcendental K y) [FiniteDimensional K⟮y⟯ L] (hπ1 : W.valuation π < 1)
    (hπ0 : W.valuation π ≠ 0) {m : ℕ} (hym : W.valuation y = W.valuation π ^ m) :
    m ≤ Module.finrank K⟮y⟯ L := by
  simpa using (linearIndependent_pow_of_valuation_eq_pow W hK hy hπ1 hπ0 hym).fintype_card_le_finrank

end
end PadicSections.G.LocalCurveModels
