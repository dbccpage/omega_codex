import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

noncomputable section

theorem exists_norm_between_of_isAlgClosed {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ x : K, a < ‖x‖ ∧ ‖x‖ < b := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have ht : 1 < b / a := (one_lt_div ha).2 hab
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖c‖ ht
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN; linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c hN0
  have hyN : ‖y‖ ^ N = ‖c‖ := by rw [← norm_pow, hy]
  have hy1 : 1 < ‖y‖ := by
    by_contra h
    push Not at h
    have := pow_le_one₀ (norm_nonneg y) h (n := N)
    linarith
  have hyt : ‖y‖ < b / a := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ (le_trans zero_le_one ht.le) h N
    linarith
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow ha hy1
  refine ⟨y ^ (k + 1), ?_, ?_⟩
  · rw [norm_zpow]; exact hk2
  · rw [norm_zpow, zpow_add_one₀ (by linarith : ‖y‖ ≠ 0)]
    calc ‖y‖ ^ k * ‖y‖ ≤ a * ‖y‖ := mul_le_mul_of_nonneg_right hk1 (by linarith)
      _ < a * (b / a) := mul_lt_mul_of_pos_left hyt ha
      _ = b := by field_simp

theorem exists_norm_between_lt_div {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] {L q₀ : ℝ}
    (hL : 0 < L) (hq0 : 0 < q₀) (hq1 : q₀ < 1) : ∃ la : K, L < ‖la‖ ∧ ‖la‖ < L / q₀ :=
  exists_norm_between_of_isAlgClosed hL ((lt_div_iff₀ hq0).2 (by nlinarith))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
