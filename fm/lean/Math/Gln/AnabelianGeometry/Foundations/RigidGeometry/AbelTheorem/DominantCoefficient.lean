import Mathlib
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem norm_sum_eq_of_dominant {S ι : Type} [NormedField S] [IsUltrametricDist S] (s : Finset ι) (t : ι → S) {i : ι} (hi : i ∈ s)
    (h : ∀ k ∈ s, k ≠ i → ‖t k‖ < ‖t i‖) : ‖∑ k ∈ s, t k‖ = ‖t i‖ := by
  rw [← Finset.add_sum_erase s t hi]
  by_cases he : (s.erase i).Nonempty
  · obtain ⟨k, hk, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty he t
    have hlt : ‖∑ k ∈ s.erase i, t k‖ < ‖t i‖ :=
      lt_of_le_of_lt hle (h k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  · rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.sum_empty, add_zero]

theorem exists_least_argmax_of_le_geometric (g : ℕ → ℝ) (C r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (hg : ∀ n, g n ≤ C * r ^ n) (h0 : 0 < g 0) :
    ∃ i, (∀ n, g n ≤ g i) ∧ ∀ k < i, g k < g i := by
  have ht : Tendsto (fun n => C * r ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds h0))
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.range (N + 1)) g ⟨0, by simp⟩
  have hp : ∃ i, ∀ n, g n ≤ g i := ⟨i0, fun n => by
    by_cases hn : n < N + 1
    · exact hi0 n (Finset.mem_range.2 hn)
    · exact ((hg n).trans (hN n (by omega)).le).trans (hi0 0 (by simp))⟩
  refine ⟨Nat.find hp, Nat.find_spec hp, fun k hk => ?_⟩
  have hnk := Nat.find_min hp hk
  simp only [not_forall, not_le] at hnk
  obtain ⟨n, hn⟩ := hnk
  exact lt_of_lt_of_le hn (Nat.find_spec hp n)

theorem norm_coeff_le_norm_zero_of_mul_eq_one {S : Type} [NormedField S] [IsUltrametricDist S] (a b : ℕ → S) (Ca Cb : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ Ca) (hb : ∀ n, ‖b n‖ ≤ Cb) (h0 : a 0 * b 0 = 1)
    (hc : ∀ n, 0 < n → ∑ i ∈ Finset.range (n + 1), a i * b (n - i) = 0) : ∀ n, ‖a n‖ ≤ ‖a 0‖ := by
  intro n0
  by_contra hlt
  rw [not_le] at hlt
  have ha0 : 0 < ‖a 0‖ := norm_pos_iff.2 (left_ne_zero_of_mul_eq_one h0)
  have hb0 : 0 < ‖b 0‖ := norm_pos_iff.2 (right_ne_zero_of_mul_eq_one h0)
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ‖a 0‖ < ‖a n0‖ * r ^ n0 := by
    have ht : Tendsto (fun r : ℝ => ‖a n0‖ * r ^ n0) (nhdsWithin 1 (Set.Iio 1)) (nhds (‖a n0‖ * 1 ^ n0)) :=
      ((continuous_const.mul (continuous_pow n0)).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, mul_one] at ht
    have hev := ht.eventually (lt_mem_nhds hlt)
    have hev2 : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 ≤ r ∧ r < 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using ⟨hr.1.le, hr.2⟩
    obtain ⟨r, hr⟩ := (hev.and hev2).exists
    exact ⟨r, hr.2.1, hr.2.2, hr.1⟩
  set fa := fun n => ‖a n‖ * r ^ n with hfa
  set fb := fun n => ‖b n‖ * r ^ n with hfb
  obtain ⟨i, hi, hi'⟩ := exists_least_argmax_of_le_geometric fa Ca r hr0 hr1 (fun n => mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hr0 n))
    (by simpa [fa] using ha0)
  obtain ⟨j, hj, hj'⟩ := exists_least_argmax_of_le_geometric fb Cb r hr0 hr1 (fun n => mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hr0 n))
    (by simpa [fb] using hb0)
  have hfai : 0 < fa i := lt_of_lt_of_le (by simpa [fa] using ha0) (hi 0)
  have hfbj : 0 < fb j := lt_of_lt_of_le (by simpa [fb] using hb0) (hj 0)
  have hfa0 : ∀ n, 0 ≤ fa n := fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)
  have hfb0 : ∀ n, 0 ≤ fb n := fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)
  have hij : i + j = 0 := by
    by_contra hne
    have hsum := hc (i + j) (by omega)
    have hdom : ‖∑ k ∈ Finset.range (i + j + 1), a k * b (i + j - k)‖ = ‖a i * b (i + j - i)‖ := by
      refine norm_sum_eq_of_dominant _ _ (Finset.mem_range.2 (by omega)) fun k hk hki => ?_
      have hk' := Finset.mem_range.1 hk
      rw [norm_mul, norm_mul, Nat.add_sub_cancel_left]
      have key : fa k * fb (i + j - k) < fa i * fb j := by
        rcases lt_or_gt_of_ne hki with h | h
        · calc fa k * fb (i + j - k) ≤ fa k * fb j := mul_le_mul_of_nonneg_left (hj _) (hfa0 k)
            _ < fa i * fb j := mul_lt_mul_of_pos_right (hi' k h) hfbj
        · calc fa k * fb (i + j - k) ≤ fa i * fb (i + j - k) := mul_le_mul_of_nonneg_right (hi k) (hfb0 _)
            _ < fa i * fb j := mul_lt_mul_of_pos_left (hj' _ (by omega)) hfai
      have hp : r ^ (i + j) = r ^ k * r ^ (i + j - k) := by rw [← pow_add]; congr 1; omega
      have e1 : fa k * fb (i + j - k) = ‖a k‖ * ‖b (i + j - k)‖ * r ^ (i + j) := by simp only [fa, fb]; rw [hp]; ring
      have e2 : fa i * fb j = ‖a i‖ * ‖b j‖ * r ^ (i + j) := by simp only [fa, fb]; rw [pow_add]; ring
      rw [e1, e2] at key
      exact lt_of_mul_lt_mul_right key (pow_nonneg hr0 _)
    rw [hsum, norm_zero, Nat.add_sub_cancel_left, norm_mul] at hdom
    have hai : ‖a i‖ ≠ 0 := fun h => by simp [fa, h] at hfai
    have hbj : ‖b j‖ ≠ 0 := fun h => by simp [fb, h] at hfbj
    exact mul_ne_zero hai hbj hdom.symm
  have hi0 : i = 0 := by omega
  have h1 := hi n0
  rw [hi0] at h1
  simp only [fa, pow_zero, mul_one] at h1
  linarith
end PadicSections.G.LocalCurveModels
