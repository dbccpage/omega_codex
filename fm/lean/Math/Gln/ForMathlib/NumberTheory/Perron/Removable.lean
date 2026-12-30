import Gln.ForMathlib.NumberTheory.Perron.Region

open Finset Complex Filter Topology

namespace Science.Perron

lemma exists_extend {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} {g : ℂ → ℝ} (hg : Continuous g) (z : ℂ)
    (h : ∀ s ∈ U, s ≠ z → DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ g s) :
    ∃ G' : ℂ → ℂ, DifferentiableOn ℂ G' U ∧ (∀ s ∈ U, ‖G' s‖ ≤ g s) ∧ ∀ s, s ≠ z → G' s = G s := by
  by_cases hz : z ∈ U
  swap
  · exact ⟨G, fun s hs => (h s hs fun e => hz (e ▸ hs)).1.differentiableWithinAt,
      fun s hs => (h s hs fun e => hz (e ▸ hs)).2, fun _ _ => rfl⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall z 1).bddAbove_image hg.continuousOn
  have hn : U ∩ Metric.closedBall z 1 ∈ 𝓝 z := inter_mem (hU.mem_nhds hz) (Metric.closedBall_mem_nhds _ one_pos)
  have hd := differentiableOn_update_limUnder_of_bddAbove (f := G) hn
    (fun s hs => (h s hs.1.1 hs.2).1.differentiableWithinAt)
    ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact (h s hs.1.1 hs.2).2.trans (hM ⟨s, hs.1.2, rfl⟩)⟩
  have hdz := hd.differentiableAt hn
  set G' := Function.update G z (limUnder (𝓝[≠] z) G)
  have hne : ∀ s, s ≠ z → G' s = G s := fun s hs => Function.update_of_ne hs _ _
  refine ⟨G', fun s hs => ?_, fun s hs => ?_, hne⟩
  · rcases eq_or_ne s z with rfl | hsz
    · exact hdz.differentiableWithinAt
    · refine ((h s hs hsz).1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hsz] with w hw using hne w hw
  · rcases eq_or_ne s z with rfl | hsz
    · refine le_of_tendsto_of_tendsto (b := 𝓝[≠] s) (hdz.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
        (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hs), self_mem_nhdsWithin] with w hw hw'
      rw [hne w hw']; exact (h w hw hw').2
    · rw [hne s hsz]; exact (h s hs hsz).2

lemma continuous_log_conductor {Q : ℝ} (hQ : 1 ≤ Q) : Continuous fun s : ℂ => Real.log (Q * (|s.im| + 2)) :=
  Continuous.log (by fun_prop) fun s => by positivity

theorem norm_sum_sub_le_of_logDeriv (c K D B : ℝ) (hc : 0 < c) :
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ (b : ℕ → ℂ) (E : ℂ → ℂ) (δ m : ℂ) (β Q : ℝ), 1 ≤ Q → ‖δ‖ ≤ 1 → ‖m‖ ≤ 1 →
      1 / 2 ≤ β → β ≤ 1 → (∀ n, 1 ≤ n → ‖b n‖ ≤ D * (1 + Real.log n)) →
      (∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re → s ≠ β → AnalyticAt ℂ E s ∧ E s ≠ 0 ∧
        ‖logDeriv E s - m / (s - β)‖ ≤ B * Real.log (Q * (|s.im| + 2))) →
      (∀ s : ℂ, 1 < s.re → logDeriv E s = δ / (s - 1) - LSeries b s) →
      ∀ x y : ℝ, 2 ≤ x → Real.log Q ≤ K * √(Real.log x) → 1 ≤ y → y ≤ x →
        ‖∑ n ∈ Icc 1 ⌊y⌋₊, b n - δ * y + m * (y ^ β / β : ℝ)‖ ≤ C * x * Real.exp (-c' * √(Real.log x)) := by
  obtain ⟨c', C, hc', hC, h⟩ := norm_sum_sub_le_of_region (c / 2) K 1 (by linarith)
  refine ⟨c', C * (|D| + |B| + 2), hc', by positivity, ?_⟩
  intro b E δ m β Q hQ hδ hm hβ hβ1 hb hE hL x y hx hQK hy hyx
  have hcont := continuous_log_conductor hQ
  obtain ⟨G, hG, hGB, hGe⟩ := exists_extend (U := {s | 1 - c / Real.log (Q * (|s.im| + 2)) < s.re})
    (isOpen_lt (continuous_const.sub (continuous_const.div hcont fun s => (ZeroFreeRegion.ell_pos hQ _).ne'))
      continuous_re) (G := fun s => -(logDeriv E s - m / (s - β)))
    (g := fun s => |B| * Real.log (Q * (|s.im| + 2)) ^ 1) (by fun_prop) β (fun s hs hsβ => by
      obtain ⟨h1, h2, h3⟩ := hE s hs hsβ
      refine ⟨DifferentiableAt.neg (DifferentiableAt.sub ?_ ?_), ?_⟩
      · exact (h1.deriv.div h1 h2).differentiableAt
      · exact (differentiableAt_const _).div (by fun_prop) (sub_ne_zero.2 hsβ)
      · rw [norm_neg, pow_one]
        exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (ZeroFreeRegion.ell_pos hQ _).le))
  have hsub : ∀ s : ℂ, 1 - c / 2 / Real.log (Q * (|s.im| + 2)) ≤ s.re →
      1 - c / Real.log (Q * (|s.im| + 2)) < s.re := fun s hs => by
    refine lt_of_lt_of_le ?_ hs
    have : 0 < Real.log (Q * (|s.im| + 2)) := ZeroFreeRegion.ell_pos hQ s.im
    gcongr; linarith
  have key := h (univ : Finset (Fin 2)) ![δ, -m] ![1, β] b G D |B| Q hQ (abs_nonneg _) hb
    (by simp [Fin.forall_fin_two]; constructor <;> [norm_num; exact ⟨by linarith, hβ1⟩])
    (hG.mono fun s hs => hsub s hs.1) (fun s hs _ => hGB s (hsub s hs))
    (fun s hs _ => by
      rw [hGe s (by rintro rfl; simp at hs; linarith), hL s hs]
      simp [Fin.sum_univ_two]; ring) x y hx hQK hy hyx
  have e : ∑ j : Fin 2, ![δ, -m] j * (y : ℂ) ^ (![1, (β : ℂ)] j) / ![1, (β : ℂ)] j = δ * y - m * (y ^ β / β : ℝ) := by
    simp [Fin.sum_univ_two, ofReal_cpow (by linarith : 0 ≤ y)]; ring
  rw [e, ← sub_add] at key
  refine key.trans ?_
  have : 0 < x := by linarith
  gcongr
  · exact le_abs_self _
  · simp [Fin.sum_univ_two]; linarith

end Science.Perron
