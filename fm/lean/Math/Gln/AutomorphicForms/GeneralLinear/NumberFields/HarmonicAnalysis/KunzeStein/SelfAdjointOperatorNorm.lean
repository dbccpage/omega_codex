import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace GeneralLinearForms.KunzeStein
namespace AllVectorsIntegrability
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {Λ : ℝ}

theorem sq_pow (hT : IsSelfAdjoint T) (k : ℕ) (ξ : H) : ‖(T ^ k) ξ‖ ^ 2 = ‖⟪(T ^ (k * 2)) ξ, ξ⟫_ℂ‖ := by
  have := (hT.pow k).isSymmetric ((T ^ k) ξ) ξ
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [mul_two, pow_add, ContinuousLinearMap.mul_apply, this, inner_self_eq_norm_sq_to_K]
  simp

theorem one_vec (hT : IsSelfAdjoint T) (hΛ : 0 < Λ) {ξ : H} {M : ℝ} (h : ∀ k, 0 < k → ‖(T ^ k) ξ‖ ≤ M * Λ ^ k) : ‖T ξ‖ ≤ Λ * ‖ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | h0
  · simp
  have ha : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have h1 : ∀ j : ℕ, (‖T ξ‖ / ‖ξ‖) ^ 2 ^ j ≤ ‖(T ^ 2 ^ j) ξ‖ / ‖ξ‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
      rw [div_pow, sq_pow hT, div_le_div_iff₀ (by positivity) ha]
      have := norm_inner_le_norm (𝕜 := ℂ) ((T ^ (2 ^ j * 2)) ξ) ξ
      nlinarith
  by_contra hc
  have h2 : 1 < ‖T ξ‖ / ‖ξ‖ / Λ := by
    rw [one_lt_div hΛ, lt_div_iff₀ ha]; exact not_le.1 hc
  have h3 := (tendsto_pow_atTop_atTop_of_one_lt h2).comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))
  obtain ⟨j, hj⟩ := (h3.eventually_gt_atTop (M / ‖ξ‖)).exists
  simp only [Function.comp] at hj
  rw [div_pow, lt_div_iff₀ (by positivity), div_mul_eq_mul_div] at hj
  exact absurd ((h1 j).trans (div_le_div_of_nonneg_right (h _ (by positivity)) ha.le)) (not_le.2 hj)

theorem all_vec (hT : IsSelfAdjoint T) (hΛ : 0 < Λ) {S : Set H} (hS : Dense (Submodule.span ℂ S : Set H))
    (h : ∀ ξ ∈ S, ∃ M, ∀ k, 0 < k → ‖(T ^ k) ξ‖ ≤ M * Λ ^ k) (ξ : H) : ‖T ξ‖ ≤ Λ * ‖ξ‖ := by
  refine hS.induction (P := fun ξ => ‖T ξ‖ ≤ Λ * ‖ξ‖) (fun ξ hξ => ?_) (isClosed_le (by fun_prop) (by fun_prop)) ξ
  have : ∃ M, ∀ k, 0 < k → ‖(T ^ k) ξ‖ ≤ M * Λ ^ k := by
    induction hξ using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨N, hN⟩ := hy
      exact ⟨M + N, fun k hk => by rw [map_add, add_mul]; exact norm_add_le_of_le (hM k hk) (hN k hk)⟩
    | smul a x _ hx =>
      obtain ⟨M, hM⟩ := hx
      exact ⟨‖a‖ * M, fun k hk => by rw [map_smul, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hM k hk) (norm_nonneg a)⟩
  obtain ⟨M, hM⟩ := this
  exact one_vec hT hΛ hM

open ContinuousLinearMap in
open scoped ENNReal NNReal in
theorem gauge (A : H →L[ℂ] H) {c : ℝ≥0} (hc : 1 ≤ c) {S : Set H} (hS : Dense (Submodule.span ℂ S : Set H))
    (h : ∀ ξ ∈ S, ∃ N : H → ℝ≥0∞, ∃ M < ∞, N ξ < ∞ ∧ (∀ η, N (A η) ≤ c * N η) ∧ (∀ η, N (adjoint A η) ≤ c * N η) ∧ ∀ η, ‖⟪adjoint A η, ξ⟫_ℂ‖ₑ ≤ M * N η)
    (ξ : H) : ‖A ξ‖ ≤ c * ‖ξ‖ := by
  have hT : IsSelfAdjoint (adjoint A * A) := IsSelfAdjoint.star_mul_self A
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le one_pos hc
  have h1 := all_vec hT (Λ := (c : ℝ) ^ 2) (by positivity) hS (fun ξ hξ => by
    obtain ⟨N, M, hM, hN, hA, hA', hi⟩ := h ξ hξ
    have h2 : ∀ k, N (((adjoint A * A) ^ k) ξ) ≤ (c ^ 2) ^ k * N ξ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
        refine (hA' _).trans ?_
        calc _ ≤ c * (c * ((c ^ 2) ^ k * N ξ)) := by gcongr; exact (hA _).trans (by gcongr)
          _ = _ := by ring
    have h3 : ∀ k, ‖⟪((adjoint A * A) ^ (k + 1)) ξ, ξ⟫_ℂ‖ ≤ (M * N ξ).toReal * ((c : ℝ) ^ 2) ^ (k + 1) := by
      intro k
      have : ‖⟪((adjoint A * A) ^ (k + 1)) ξ, ξ⟫_ℂ‖ₑ ≤ M * N ξ * ((c : ℝ≥0∞) ^ 2) ^ (k + 1) := by
        rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
        refine (hi _).trans ?_
        calc _ ≤ M * (1 * (c * ((c ^ 2) ^ k * N ξ))) := by
              rw [one_mul]; gcongr; exact (hA _).trans (by gcongr; exact h2 k)
          _ ≤ M * (c * (c * ((c ^ 2) ^ k * N ξ))) := by gcongr; exact_mod_cast hc
          _ = _ := by ring
      have := ENNReal.toReal_mono (by finiteness) this
      rw [ENNReal.toReal_mul] at this
      simpa using this
    refine ⟨√(M * N ξ).toReal, fun k hk => ?_⟩
    refine abs_le_of_sq_le_sq' (h := ?_) (hb := by positivity) |>.2
    obtain ⟨j, hj⟩ : ∃ j, k * 2 = j + 1 := ⟨k * 2 - 1, by omega⟩
    rw [sq_pow hT, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ← pow_mul, hj]
    exact h3 j) ξ
  refine abs_le_of_sq_le_sq' (h := ?_) (hb := by positivity) |>.2
  have e : ‖A ξ‖ ^ 2 = ‖⟪(adjoint A * A) ξ, ξ⟫_ℂ‖ := by
    rw [ContinuousLinearMap.mul_apply, adjoint_inner_left, inner_self_eq_norm_sq_to_K]; simp
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have := norm_nonneg ξ
  nlinarith
end AllVectorsIntegrability
end GeneralLinearForms.KunzeStein
