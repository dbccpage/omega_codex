import Mathlib

namespace AbsoluteGrothendieck.WittFrames.NormedHahnSeries
noncomputable section
open Polynomial

variable {E : Type} [NormedField E] [IsUltrametricDist E]

theorem nrm_one_of_mem (k : Subfield E) (hk : ∀ a ∈ k, ‖a‖ ≤ 1) {c : E} (hc : c ∈ k)
    (h0 : c ≠ 0) : ‖c‖ = 1 := by
  have h1 := hk c hc
  have h2 := hk c⁻¹ (k.inv_mem hc)
  rw [norm_inv] at h2
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 h0
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem nrm_le_one_of_isIntegral (k : Subfield E) (hk : ∀ a ∈ k, ‖a‖ ≤ 1) (z : E)
    (hz : IsIntegral k z) : ‖z‖ ≤ 1 := by
  obtain ⟨P, hPm, hPz⟩ := hz
  by_contra hlt
  have hlt' : 1 < ‖z‖ := not_le.1 hlt
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, map_one, one_mul] at hPz
  have he : z ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree, algebraMap k E (P.coeff i) * z ^ i) := by
    linear_combination hPz
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [h0, pow_zero, Finset.range_zero, Finset.sum_empty, neg_zero] at he
    exact one_ne_zero he
  have hsum : ∀ i ∈ Finset.range P.natDegree,
      ‖algebraMap k E (P.coeff i) * z ^ i‖ ≤ ‖z‖ ^ (P.natDegree - 1) := by
    intro i hi
    rw [norm_mul, norm_pow]
    have hi' : i ≤ P.natDegree - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖algebraMap k E (P.coeff i)‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ i :=
          mul_le_mul_of_nonneg_right (hk _ (P.coeff i).2) (by positivity)
      _ ≤ ‖z‖ ^ (P.natDegree - 1) := by rw [one_mul]; exact pow_le_pow_right₀ hlt'.le hi'
  have hb := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hsum
  have key : ‖z‖ ^ P.natDegree ≤ ‖z‖ ^ (P.natDegree - 1) := by
    rw [← norm_pow, he, norm_neg]; exact hb
  exact absurd key (not_le.2 (pow_lt_pow_right₀ hlt' (by omega)))

theorem nrm_aeval (k : Subfield E) [IsAlgClosed k] (hk : ∀ a ∈ k, ‖a‖ ≤ 1) (z : E)
    (hz : ‖z‖ ≤ 1) (hfar : ∀ a ∈ k, 1 ≤ ‖z - a‖) :
    ∀ (n : ℕ) (r : Polynomial k), r.natDegree = n → r ≠ 0 → ‖aeval z r‖ = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r hn hr
  by_cases hd : r.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd, aeval_C]
    apply nrm_one_of_mem k hk (r.coeff 0).2
    intro h0
    apply hr
    have hc : r.coeff 0 = 0 := (algebraMap k E).injective (h0.trans (map_zero _).symm)
    rw [eq_C_of_natDegree_eq_zero hd, hc, C_0]
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r
      (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hd)).ne'
    have hmul : (X - C a) * (r /ₘ (X - C a)) = r := mul_divByMonic_eq_iff_isRoot.2 ha
    have hq : r /ₘ (X - C a) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hr hmul.symm
    have hdeg : r.natDegree = 1 + (r /ₘ (X - C a)).natDegree := by
      conv_lhs => rw [← hmul]
      rw [natDegree_mul (X_sub_C_ne_zero a) hq, natDegree_X_sub_C]
    have hlin : ‖aeval z (X - C a)‖ = 1 := by
      rw [map_sub, aeval_X, aeval_C]
      have hup : ‖z - algebraMap k E a‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
        rw [norm_neg]
        exact max_le hz (hk _ a.2)
      exact le_antisymm hup (hfar _ a.2)
    rw [← hmul, map_mul, norm_mul, hlin, one_mul]
    exact ih _ (by omega) _ rfl hq

theorem adj_le (k : Subfield E) [IsAlgClosed k] (hk : ∀ a ∈ k, ‖a‖ ≤ 1) (z : E)
    (hz : ‖z‖ ≤ 1) (hfar : ∀ a ∈ k, 1 ≤ ‖z - a‖) :
    ∀ x ∈ IntermediateField.adjoin k {z}, ‖x‖ ≤ 1 := by
  intro x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := z) x).1 hx
  rw [norm_div]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  rw [nrm_aeval k hk z hz hfar _ r rfl hr, nrm_aeval k hk z hz hfar _ s rfl hs, div_one]

end
end AbsoluteGrothendieck.WittFrames.NormedHahnSeries
