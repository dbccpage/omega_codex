import Gln.GaussianModel.AllRanks.Limit.ToricClasses.ToricLimits

namespace Grand.Limit.Build.Model

open Pointwise
open Chow (of)

variable {E P : Type} [AddCommGroup E] [Module ℚ E] [Divisors P] {n : ℕ} (m : Model E n P)

theorem exists_pull (f : P → P) (g : E →+ E) (hv : ∀ p, m.val (f p) = (m.val p).comp g) {C : ℝ} (hw : ∀ p, m.weak (f p) ≤ C * m.weak p) :
    ∃ T : m.gauge.Ring →ₐ[ℂ] m.gauge.Ring, (∃ C, ∀ x, ‖T x‖ ≤ C * ‖x‖) ∧ (∀ u, Tame u → T (m.lim u) = m.lim fun p => u (f p)) ∧ ∀ χ : ℝ,
      (∀ Δ : Fin (2 * n) → Val E → ℝ, (∀ i, IsPolytope (Δ i)) → m.Y.num (∏ i, of fun G => Δ i (G.comp g)) = χ * m.Y.num (∏ i, of (Δ i))) →
      ∀ x, m.num (T x) = χ * m.num x := by
  obtain ⟨K, hK⟩ := exists_rat_gt (max C 1)
  obtain ⟨hC, K1⟩ := max_le_iff.1 hK.le
  have K0 := one_pos.trans_le K1
  have i : 0 ≤ K⁻¹ := inv_nonneg.2 (mod_cast K0.le)
  have le {D M} (h : m.ToricDivisorBoundedBy D M) (hM : 0 ≤ M) : m.ToricDivisorBoundedBy (fun G => D (G.comp g)) (K * M) := fun p =>
    (hv p ▸ h (f p)).trans ((mul_le_mul_of_nonneg_left ((hw p).trans (mul_le_mul_of_nonneg_right hC (m.weak_pos p).le)) hM).trans_eq (by ring))
  have dom {D M} (h : m.Dom D M) (hM : 0 ≤ M) : m.Dom (fun G => D (G.comp g)) (K * M) :=
    let ⟨_, _, a, b, c, d, e⟩ := h; ⟨_, _, a.comp g, b.comp g, le c hM, le d hM, by rw [e]; rfl⟩
  have one {D} (h : m.Dom D 1) : ∃ D', m.Dom D' 1 ∧ Chow.map g (of D) = (K : ℝ) • of D' ∧ ∀ r ≥ 0, m.ToricDivisorBoundedBy D r → m.ToricDivisorBoundedBy D' r :=
    ⟨_, ((dom h zero_le_one).smul i).mono (by simp [K0.ne']),
      by rw [Chow.of_ratCast_smul (h.toric.comp g), Rat.cast_inv, smul_inv_smul₀ K0.ne', Chow.map_of g h.toric],
      fun r hr l => ((le l hr).smul (mod_cast i)).mono (by simp [K0.ne'])⟩
  have many (k) : ∀ y ∈ m.ball ^ k, ∃ y' ∈ m.ball ^ k, Chow.map g y = (K : ℝ) ^ k • y' := by
    induction k with
    | zero => simp
    | succ k ih =>
      rintro _ ⟨y, hy, _, ⟨D, h, rfl⟩, rfl⟩
      obtain ⟨y', hy', e⟩ := ih y hy
      obtain ⟨D', d, e', -⟩ := one h
      exact ⟨_, Set.mul_mem_mul hy' ⟨D', d, rfl⟩, by rw [map_mul, e, e', smul_mul_smul, pow_succ]⟩
  obtain ⟨T, c, b, hT⟩ := m.gauge.exists_map (Chow.map g) (M := ((K : ℝ) ^ (2 * n + 2)) ^ m.gauge.σ) fun s hs => by
    obtain ⟨j, hj, s', hs', e⟩ : ∃ j ≤ 2 * n + 2, ∃ s' ∈ m.gauge.S, Chow.map g s = (K : ℝ) ^ j • s' := by
      obtain rfl | ⟨k, c, J, D, y, hJ, d, l, hy, b, rfl⟩ := hs
      · exact ⟨0, by omega, 1, one_mem _, by simp⟩
      obtain ⟨y', hy', e⟩ := many k y hy
      obtain ⟨D', d', e', l'⟩ := one d
      rw [map_smul, map_mul, e, e', smul_mul_smul, ← pow_succ']
      obtain lt | ge := lt_or_ge k (2 * n + 2)
      · exact ⟨k + 1, lt, _, .inr ⟨k, c, J, D', y', hJ, d', l' _ (by positivity) l, hy', b, rfl⟩, smul_comm ..⟩
      · exact ⟨0, by omega, _, .inr ⟨k, c * K ^ (k + 1), J, D', y', hJ, d', l' _ (by positivity) l, hy', by omega, rfl⟩, by simp [smul_smul]⟩
    rw [e]
    exact (m.gauge.norm_inc_le hs' _).trans (Real.rpow_le_rpow (abs_nonneg _) ((abs_of_pos (pow_pos K0 _)).trans_le (pow_le_pow_right₀ K1 hj)) m.gauge.σ_pos.le)
  refine ⟨T, ⟨_, b⟩, fun u t => ?_, fun χ h => ?_⟩
  · obtain ⟨D, a⟩ := m.approx_tame t
    have a' : m.Approx (fun p => u (f p)) fun j G => D j (G.comp g) := by
      obtain ⟨M, hM, h⟩ := a
      refine ⟨K * M, by positivity, fun j => ⟨mul_assoc _ M _ ▸ dom (h j).1 (by positivity), fun p => (hv p ▸ (h j).2 (f p)).trans ?_⟩⟩
      rw [mul_comm _ M, mul_assoc, ← mul_div_assoc (K : ℝ)]
      gcongr; exact (hw p).trans (mul_le_mul_of_nonneg_right hC (m.weak_pos p).le)
    exact tendsto_nhds_unique (((c.tendsto _).comp a.tendsto).congr fun j => by rw [Function.comp_apply, hT, Chow.map_of g (a.toric j)]) a'.tendsto
  · have e (x) : m.Y.num (Chow.map g x) = χ * m.Y.num x := by
      refine Chow.induction x (by simp +contextual [mul_add]) fun c k Δ p => ?_
      simp only [map_smul, map_prod, Chow.map_of g (p _).toric]
      obtain rfl | ne := eq_or_ne k (2 * n)
      · rw [h Δ p, mul_smul_comm]
      · simp [m.Y.graded _ ne]
    exact m.gauge.induction (isClosed_eq (m.num.continuous.comp' c) (m.num.continuous.const_mul _)) (by simp [hT, num_inc, e, mul_left_comm])
      (by simp +contextual [mul_add])

end Grand.Limit.Build.Model
