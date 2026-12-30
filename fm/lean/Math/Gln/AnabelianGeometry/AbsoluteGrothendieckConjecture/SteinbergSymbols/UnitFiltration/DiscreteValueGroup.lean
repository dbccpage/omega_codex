import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
namespace AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
noncomputable section
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem isCompact_unitBall_of_isCompact_closedBall (hc : IsCompact (Metric.closedBall (0 : K) 1)) :
    IsCompact (Metric.ball (0 : K) 1) :=
  hc.of_isClosed_subset (IsUltrametricDist.isClosed_ball 0 1) Metric.ball_subset_closedBall

theorem exists_max_norm_mem_unitBall (hc : IsCompact (Metric.closedBall (0 : K) 1)) :
    ∃ π ∈ Metric.ball (0 : K) 1, ∀ y ∈ Metric.ball (0 : K) 1, ‖y‖ ≤ ‖π‖ := by
  obtain ⟨π, hπ, h⟩ := (isCompact_unitBall_of_isCompact_closedBall hc).exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  exact ⟨π, hπ, fun y hy => h hy⟩

theorem exists_discrete_valueGroup_of_isCompact (hc : IsCompact (Metric.closedBall (0 : K) 1)) {x : K} (h0 : 0 < ‖x‖) (h1 : ‖x‖ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (∃ π : K, ‖π‖ = ρ) ∧ ∀ y : K, y ≠ 0 → ∃ n : ℤ, ‖y‖ = ρ ^ n := by
  obtain ⟨π, hπ, hmax⟩ := exists_max_norm_mem_unitBall hc
  rw [mem_ball_zero_iff] at hπ
  have hx := hmax x (by rwa [mem_ball_zero_iff])
  have hρ : 0 < ‖π‖ := h0.trans_le hx
  refine ⟨‖π‖, hρ, hπ, ⟨π, rfl⟩, fun y hy => ?_⟩
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hy0 ((one_lt_inv₀ hρ).2 hπ)
  rw [inv_zpow] at hn1 hn2
  have hp : 0 < ‖π‖ ^ (n + 1) := zpow_pos hρ _
  have hq : 0 < ‖π‖ ^ n := zpow_pos hρ _
  have hle : ‖y * π ^ (n + 1)‖ ≤ 1 := by
    rw [norm_mul, norm_zpow]
    calc ‖y‖ * ‖π‖ ^ (n + 1) ≤ (‖π‖ ^ (n + 1))⁻¹ * ‖π‖ ^ (n + 1) := mul_le_mul_of_nonneg_right hn2 hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have hgt : ‖π‖ < ‖y * π ^ (n + 1)‖ := by
    rw [norm_mul, norm_zpow, zpow_add_one₀ hρ.ne', ← mul_assoc]
    have : 1 < ‖y‖ * ‖π‖ ^ n := by
      calc (1 : ℝ) = (‖π‖ ^ n)⁻¹ * ‖π‖ ^ n := (inv_mul_cancel₀ hq.ne').symm
        _ < ‖y‖ * ‖π‖ ^ n := mul_lt_mul_of_pos_right hn1 hq
    nlinarith
  have heq : ‖y * π ^ (n + 1)‖ = 1 := by
    by_contra hne
    have := hmax _ (by rw [mem_ball_zero_iff]; exact lt_of_le_of_ne hle hne)
    linarith
  refine ⟨-(n + 1), ?_⟩
  rw [norm_mul, norm_zpow] at heq
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left heq

end
end AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
