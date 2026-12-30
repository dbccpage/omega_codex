import Gln.GaussianModel.AllRanks.Chain.Valuation.SmoothedChainUnits

noncomputable section

namespace Grand.Entry.Probe

open MeasureTheory Filter Topology 𝔸 Set Real
open Matrix hiding vec

variable {n j j' : ℕ} {c c' : Chain n} {b : BlurredBall n j} {b' : BlurredBall n j'}

variable (b b') in
def AtomsSubset : Prop :=
  ∀ t, ∃ t', b'.fin t' = b.fin t ∧ (b'.pos fun i => t' i) = (b.pos fun i => t i) ∧ (b'.quad fun i => t' i) = b.quad fun i => t i

theorem AtomsSubset.measure_eq (h : AtomsSubset b b') (h' : AtomsSubset b' b) (q : b'.q' = b.q') : b.measure = b'.measure := by
  choose f F P Q using h
  have : f.Bijective := ⟨fun s t e => b.injective_fin (by rw [← F, e, F]), fun t => (h' t).imp fun s e => b'.injective_fin ((F s).trans e.1)⟩
  rw [BlurredBall.measure, BlurredBall.measure, ← Measure.sum_comp_equiv (.ofBijective f this)]
  simp only [Function.comp_def, Equiv.ofBijective_apply, F, P, Q, q]

theorem AtomsSubset.flow (h : AtomsSubset b b') (a) : AtomsSubset (b.flow a) (b'.flow a) := fun t =>
  (h t).imp fun _ e => ⟨e.1, e.2.1, by rw [Chain.SmoothedBallAction.quad_flow, Chain.SmoothedBallAction.quad_flow, e.2.2]⟩

theorem flow_congr (e : b.measure = b'.measure) (a) : (b.flow a).measure = (b'.flow a).measure :=
  (AtomsSubset.flow (Chain.SmoothedBallAction.exists_atom_eq e).2 a).measure_eq (.flow (Chain.SmoothedBallAction.exists_atom_eq e.symm).2 a)
    (congrArg (exp (2 * a) • ·) (Chain.SmoothedBallAction.exists_atom_eq e).1)

theorem exists_time (h : c.IsSmoothedChain b) {t : Fin j → ℚ} (z : t ≠ 0) : ∃ τ, √(b.quad fun i => t i) = exp (τ / c.z) :=
  ⟨log √(b.quad fun i => t i) * c.z, by rw [mul_div_cancel_right₀ _ h.z_pos.ne', exp_log (sqrt_pos.2 (h.quad_pos z))]⟩

theorem z_eq (e : c.G = c'.G) : c.z = c'.z := by simp only [Chain.z, Chain.anomaly, e]

theorem eq_of_single (e : c.z = c'.z) {τ τ'} (h : ∀ᶠ w in atTop, single c w τ = single c' w τ') : τ = τ' := by
  obtain ⟨m, a, s, c₀, C, -, o, H⟩ := richardson_extrapolation_single_atom n 0
  have key (c : Chain n) (τ) : Tendsto (fun w => ∑ i, a i * single c (s i * w) τ) atTop (𝓝 (τ + c₀ * c.z)) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (g := fun w => C * c.z * (spread c τ / w)) (.of_forall fun _ => dist_nonneg)
      ((eventually_gt_atTop 0).mono fun w p => by simpa [Real.dist_eq, sub_sub] using H c w τ p)
      (by simpa using (tendsto_id.const_div_atTop (spread c τ)).const_mul (C * c.z))
  have := tendsto_nhds_unique_of_eventuallyEq (key c τ) (key c' τ') <|
    (eventually_all.2 fun i => (tendsto_id.const_mul_atTop (one_pos.trans_le (o i))).eventually h).mono fun w k =>
      Finset.sum_congr rfl fun i _ => congrArg _ (k i)
  simpa [e] using this

variable (h : c.IsSmoothedChain b) (h' : c'.IsSmoothedChain b') (e : c.G = c'.G)
include h h' e

theorem q'_eq : b.q' = b'.q' := by
  obtain ⟨τ, k, k'⟩ := ((eventually_blur h.z_pos).and (eventually_blur h'.z_pos)).exists
  have one (ξ : Euc (Fin n)) (u : ‖ξ‖ = 1) : ξ ⬝ᵥ blur c τ *ᵥ ξ = ξ ⬝ᵥ blur c' τ *ᵥ ξ :=
    tendsto_nhds_unique (k ξ u) (by simpa only [across, e, z_eq e] using k' ξ u)
  have all (ξ : Euc (Fin n)) : ξ ⬝ᵥ b.q' *ᵥ ξ = ξ ⬝ᵥ b'.q' *ᵥ ξ := by
    obtain rfl | z := eq_or_ne ξ 0
    · simp
    simpa [blur_of_blurred h, blur_of_blurred h', z_eq e, smul_mulVec, mulVec_smul, z] using one _ (norm_smul_inv_norm (𝕜 := ℝ) z)
  exact BallForms.eq_of_form_eq b.q'_nonneg.1 b'.q'_nonneg.1 fun t => all (.toLp 2 _)

theorem partnered : AtomsSubset b b' := fun t => by
  obtain rfl | z := eq_or_ne t 0
  · exact ⟨0, by simp, by simp only [Chain.SmoothedBallAction.pos_cast_zero], by simp only [Chain.SmoothedBallAction.quad_cast_zero]⟩
  have U : unit c' = unit c := by unfold unit; rw [e]
  have L : Low c' = Low c := by unfold Low; rw [U]
  obtain ⟨τ, T⟩ := exists_time h z
  have low : ∀ᶠ w in atTop, Low c w (τ + 2 * c.z) (b.fin t) (b.pos fun i => t i) := by
    filter_upwards [eventually_exact h T, eventually_gt_atTop 0] with w k p ε l using k.1.eventually_le_const (by linarith [single_le (c := c) p τ])
  obtain ⟨w, l, k⟩ := (low.and (eventually_near h' (τ + 2 * c.z))).exists
  obtain ⟨t', f, -⟩ := k _ _ (L ▸ l)
  obtain ⟨τ', T'⟩ := exists_time h' (t := t') fun o => z (b.injective_fin (by simp [← f, o]))
  have P : (b'.pos fun i => t' i) = b.pos fun i => t i := by
    obtain ⟨w, l, ⟨-, r⟩, ⟨-, r'⟩, k, k'⟩ := (low.and <| (eventually_exact h T).and <| (eventually_exact h' T').and <|
      (eventually_near h (τ + 2 * c.z)).and (eventually_near h' (τ + 2 * c.z))).exists
    replace k (u) := k u (b.fin t)
    replace k' (u) := k' u (b'.fin t')
    simp only [b.injective_fin.eq_iff, b'.injective_fin.eq_iff, exists_eq_left] at k k'
    rw [L, f] at r' k'
    generalize b.pos (fun i => t i) = x, b'.pos (fun i => t' i) = x' at l r r' k k' ⊢
    have (m : ℕ) : Low c w (τ + 2 * c.z) (b.fin t) (x + (2 * m : ℝ) • (x' - x)) := by
      induction m with
      | zero => simpa
      | succ m i =>
        replace i := r _ _ (by simpa only [sub_add_cancel_left, norm_neg] using (k _ i).le) i
        rw [show x - (2 * m : ℝ) • (x' - x) = x' + (2 * m + 1 : ℝ) • (x - x') by module] at i
        convert r' _ _ (by simpa only [sub_add_cancel_left, norm_neg] using (k' _ i).le) i using 1
        push_cast; module
    by_contra ne
    obtain ⟨m, g⟩ := exists_nat_gt (w / ‖x' - x‖)
    rw [div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 ne))] at g
    have := k _ (this m)
    rw [sub_add_cancel_left, norm_neg, norm_smul_of_nonneg (by positivity)] at this
    linarith
  obtain rfl : τ = τ' := eq_of_single (z_eq e) <| ((eventually_exact h T).and (eventually_exact h' T')).mono fun w k =>
    tendsto_nhds_unique k.1.1 (by simpa only [U, P, f] using k.2.1)
  exact ⟨t', f, P, by rw [← sqrt_inj (b'.zero_le_quad _) (b.zero_le_quad _), T, T', z_eq e]⟩

theorem _root_.Grand.Chain.IsSmoothedChain.measure_eq_of_G : b.measure = b'.measure :=
  (partnered h h' e).measure_eq (partnered h' h e.symm) (q'_eq h h' e).symm

end Grand.Entry.Probe
