import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.ApproximatingQuotients

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Filter Topology
section
variable {p : ℕ} [Fact p.Prime]

theorem tendsto_padicLogQuotient_limUnder {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : Tendsto (padicLogQuotient u) atTop (𝓝 (limUnder atTop (padicLogQuotient u))) := by
  have h2 := two_le_prime_cast_real (p := p)
  refine CauchySeq.tendsto_limUnder (cauchySeq_of_le_geometric (p : ℝ)⁻¹ (p * ‖u - 1‖ ^ 2)
    (inv_lt_one_of_one_lt₀ (by linarith)) fun n => ?_)
  rw [dist_comm, dist_eq_norm]
  exact norm_padicLogQuotient_succ_sub_le h n

theorem norm_limUnder_padicLogQuotient_sub_le {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : ‖limUnder atTop (padicLogQuotient u) - (u - 1)‖ ≤ p * ‖u - 1‖ ^ 2 := by
  have h2 := two_le_prime_cast_real (p := p)
  refine le_of_tendsto' ((tendsto_padicLogQuotient_limUnder h).sub_const (u - 1)).norm fun k => ?_
  induction k with
  | zero => simp [padicLogQuotient]; positivity
  | succ k ih =>
    rw [← sub_add_sub_cancel _ (padicLogQuotient u k)]
    refine padicComplex_norm_add_le_of_le₆ ((norm_padicLogQuotient_succ_sub_le h k).trans ?_) ih
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith)))

theorem limUnder_lg_a_mul {u v : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (h' : ‖v - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    limUnder atTop (padicLogQuotient (u * v)) = limUnder atTop (padicLogQuotient u) + limUnder atTop (padicLogQuotient v) := by
  have t1 := (tendsto_padicLogQuotient_limUnder (norm_mul_sub_one_le_zpow_neg_two h h')).sub ((tendsto_padicLogQuotient_limUnder h).add (tendsto_padicLogQuotient_limUnder h'))
  have t2 : Tendsto (fun k => padicLogQuotient (u * v) k - (padicLogQuotient u k + padicLogQuotient v k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (tendsto_mul_inv_p_pow_zero (p := p) (‖u - 1‖ * ‖v - 1‖))
    have e : padicLogQuotient (u * v) k - (padicLogQuotient u k + padicLogQuotient v k) = ((u ^ p ^ k - 1) * (v ^ p ^ k - 1)) / p ^ k := by
      simp only [padicLogQuotient, mul_pow]
      ring
    rw [e]
    apply norm_div_prime_pow_le₂
    rw [norm_mul, sq, mul_mul_mul_comm]
    exact mul_le_mul (norm_pow_pow_sub_one_le h k) (norm_pow_pow_sub_one_le h' k) (norm_nonneg _) (by positivity)
  exact sub_eq_zero.1 (tendsto_nhds_unique t1 t2)

theorem limUnder_lg_a_pow {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (n : ℕ) :
    limUnder atTop (padicLogQuotient (u ^ n)) = n * limUnder atTop (padicLogQuotient u) := by
  induction n with
  | zero =>
    have := limUnder_lg_a_mul (norm_pow_sub_one_le_zpow_neg_two h 0) h
    rw [pow_zero, one_mul] at this
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linear_combination -this
  | succ n ih => rw [pow_succ, limUnder_lg_a_mul (norm_pow_sub_one_le_zpow_neg_two h n) h, ih]; push_cast; ring

theorem exists_padicLog : ∃ lg : ℂ_[p] → ℂ_[p], IsPadicLogOnNormOne lg := by
  have key : ∀ u : ℂ_[p], ∃ y : ℂ_[p], ‖u‖ = 1 → ∀ M : ℕ, ‖u ^ M - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) →
      limUnder atTop (padicLogQuotient (u ^ M)) = M * y := by
    intro u
    by_cases hu : ‖u‖ = 1
    · obtain ⟨N, hN, h⟩ := exists_norm_pow_sub_one_le_zpow_neg_two hu
      refine ⟨limUnder atTop (padicLogQuotient (u ^ N)) / N, fun _ M hM => ?_⟩
      have h1 := limUnder_lg_a_pow h M
      have h2 := limUnder_lg_a_pow hM N
      rw [← pow_mul, mul_comm M N, pow_mul, h1] at h2
      have : (N : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      field_simp
      linear_combination -h2
    · exact ⟨0, fun h => absurd h hu⟩
  choose lg hl using key
  refine ⟨lg, fun u v hu hv => ?_, fun u h => ?_⟩
  · obtain ⟨N, hN, h⟩ := exists_norm_pow_sub_one_le_zpow_neg_two hu
    obtain ⟨M, hM, h'⟩ := exists_norm_pow_sub_one_le_zpow_neg_two hv
    have a1 := norm_pow_sub_one_le_zpow_neg_two h M
    have a2 := norm_pow_sub_one_le_zpow_neg_two h' N
    rw [← pow_mul] at a1 a2
    rw [mul_comm M N] at a2
    have a3 := norm_mul_sub_one_le_zpow_neg_two a1 a2
    have e := limUnder_lg_a_mul a1 a2
    rw [← mul_pow] at a3 e
    rw [hl u hu _ a1, hl v hv _ a2, hl _ (by rw [norm_mul, hu, hv, one_mul]) _ a3, ← mul_add] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.mul_pos hN hM).ne') e
  · have := hl u (norm_eq_one_of_norm_sub_one_lt_one₂ (prime_mul_le_half_and_lt_one h).2) 1 (by rwa [pow_one])
    rw [pow_one, Nat.cast_one, one_mul] at this
    rw [← this]
    exact norm_limUnder_padicLogQuotient_sub_le h

variable {lg : ℂ_[p] → ℂ_[p]}

theorem padicLog_pow_of_norm_eq_one₂ (H : IsPadicLogOnNormOne lg) {u : ℂ_[p]} (hu : ‖u‖ = 1) (n : ℕ) : lg (u ^ n) = n * lg u := by
  induction n with
  | zero =>
    have := H.1 1 u norm_one hu
    rw [one_mul] at this
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linear_combination -this
  | succ n ih => rw [pow_succ, H.1 _ _ (by rw [norm_pow, hu, one_pow]) hu, ih]; push_cast; ring

theorem tendsto_padicLogQuotient_padicLog (H : IsPadicLogOnNormOne lg) {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : Tendsto (padicLogQuotient u) atTop (𝓝 (lg u)) := by
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (tendsto_mul_inv_p_pow_zero (p := p) (p * ‖u - 1‖ ^ 2))
  have e : lg u - padicLogQuotient u k = (lg (u ^ p ^ k) - (u ^ p ^ k - 1)) / p ^ k := by
    rw [padicLog_pow_of_norm_eq_one₂ H (norm_eq_one_of_norm_sub_one_lt_one₂ (prime_mul_le_half_and_lt_one h).2), padicLogQuotient]
    push_cast
    field_simp
  rw [norm_sub_rev, e]
  apply norm_div_prime_pow_le₂
  refine (H.2 _ (norm_pow_sub_one_le_zpow_neg_two h _)).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  exact norm_pow_pow_sub_one_le h k

theorem norm_padicLog_sub_le_half (H : IsPadicLogOnNormOne lg) {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : ‖lg u - (u - 1)‖ ≤ ‖u - 1‖ / 2 := by
  have := (prime_mul_le_half_and_lt_one h).1
  have := norm_nonneg (u - 1)
  refine (H.2 u h).trans ?_
  nlinarith

theorem continuousOn_padicLog_unitSphere (H : IsPadicLogOnNormOne lg) : ContinuousOn lg {u | ‖u‖ = 1} := by
  have h0 : (0 : ℝ) < p := by linarith [two_le_prime_cast_real (p := p)]
  rw [Metric.continuousOn_iff]
  intro u hu ε he
  refine ⟨min ε ((p : ℝ) ^ (-2 : ℤ)), lt_min he (by positivity), fun v hv h => ?_⟩
  have hu : ‖u‖ = 1 := hu
  have hv : ‖v‖ = 1 := hv
  have u0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [dist_eq_norm] at h ⊢
  have e : ‖v / u - 1‖ = ‖v - u‖ := by rw [div_sub_one u0, norm_div, hu, div_one]
  rw [← e, lt_min_iff] at h
  have e2 := H.1 (v / u) u (by rw [norm_div, hu, hv, div_one]) hu
  rw [div_mul_cancel₀ _ u0] at e2
  rw [e2, add_sub_cancel_right, ← sub_add_cancel (lg (v / u)) (v / u - 1)]
  exact (padicComplex_norm_add_le_of_le₆ ((norm_padicLog_sub_le_half H h.2.le).trans (half_le_self (norm_nonneg _))) le_rfl).trans_lt h.1
end

theorem padic_log_existence : PadicLogExistenceAndContinuity := by
  intro p _
  refine ⟨exists_padicLog, fun lg H => ⟨continuousOn_padicLog_unitSphere H, fun u hu => ⟨fun h0 => ?_, fun h => ?_⟩, fun σ u hs hu => ?_, fun S u hS hm hu => ?_⟩⟩
  · obtain ⟨N, hN, h⟩ := exists_norm_pow_sub_one_le_zpow_neg_two hu
    have := norm_padicLog_sub_le_half H h
    rw [padicLog_pow_of_norm_eq_one₂ H hu, h0, mul_zero, zero_sub, norm_neg] at this
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))⟩
  · obtain ⟨N, hN, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h1 := padicLog_pow_of_norm_eq_one₂ H hu N
    have h2 := padicLog_pow_of_norm_eq_one₂ H hu 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h2
    rw [h, h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 hN.ne')
  · obtain ⟨N, hN, h⟩ := exists_norm_pow_sub_one_le_zpow_neg_two hu
    have h' : ‖σ u ^ N - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rw [← map_pow, ← map_one σ, ← map_sub, hs]; exact h
    have hc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hs).continuous
    have t1 := (hc.tendsto _).comp (tendsto_padicLogQuotient_padicLog H h)
    have e : σ ∘ padicLogQuotient (u ^ N) = padicLogQuotient (σ u ^ N) := by
      funext k
      simp [padicLogQuotient]
    rw [e] at t1
    have := tendsto_nhds_unique (tendsto_padicLogQuotient_padicLog H h') t1
    rw [padicLog_pow_of_norm_eq_one₂ H hu, padicLog_pow_of_norm_eq_one₂ H ((hs u).trans hu), map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hN.ne') this
  · obtain ⟨N, hN, h⟩ := exists_norm_pow_sub_one_le_zpow_neg_two hu
    haveI : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule S) := hS
    have hc : IsClosed (S : Set ℂ_[p]) := (Subalgebra.toSubmodule S).closed_of_finiteDimensional
    have dv : ∀ (x : ℂ_[p]) (n : ℕ), x ∈ S → x / n ∈ S := fun x n hx => by
      rw [div_eq_mul_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_inv₀]
      exact S.mul_mem hx (S.algebraMap_mem _)
    have h1 : lg (u ^ N) ∈ S := by
      refine hc.mem_of_tendsto (tendsto_padicLogQuotient_padicLog H h) (Eventually.of_forall fun k => ?_)
      have := dv _ (p ^ k) (S.sub_mem (S.pow_mem (S.pow_mem hm N) (p ^ k)) S.one_mem)
      rw [Nat.cast_pow] at this
      exact this
    have h2 := dv _ N h1
    rwa [padicLog_pow_of_norm_eq_one₂ H hu, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN.ne')] at h2
end ProPGrothendieck.MeasureValuedCocycles
