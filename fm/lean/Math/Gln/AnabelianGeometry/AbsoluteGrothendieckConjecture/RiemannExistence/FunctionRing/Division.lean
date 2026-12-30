import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
open Polynomial Filter Topology AbsoluteGrothendieck.RiemannExistenceFunctionRing
noncomputable section

theorem as_div : Div_Cut := by
  intro G _ _ m a g f c hf hc h0
  classical
  obtain ⟨h1, k, C, h2⟩ := hf
  set T : G → ℂ → ℂ := fun x u => if u.re ≤ c.re then f u x else f u (jmp a g c * x) with hT
  have hTa : ∀ x : G, AnalyticAt ℂ (T x) c := h1 c hc
  have hT0 : ∀ x : G, T x c = 0 := fun x => (if_pos le_rfl).trans (h0 x)
  have hds : ∀ x : G, AnalyticAt ℂ (dslope (T x) c) c := fun x => by
    obtain ⟨p, hp⟩ := hTa x
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  set f1 : ℂ → G → ℂ := fun u x => if u = c then deriv (T x) c else f u x / (u - c) with hf1
  have hgl : ∀ (x : G) (u : ℂ), (if u.re ≤ c.re then f1 u x else f1 u (jmp a g c * x)) = dslope (T x) c u := by
    intro x u
    by_cases hu : u = c
    · rw [hu, if_pos le_rfl, dslope_same]; exact if_pos rfl
    · rw [dslope_of_ne _ hu, slope_def_field, hT0, sub_zero]
      simp only [hf1, hT, if_neg hu]
      split_ifs <;> rfl
  have hb : ∀ x : G, ∃ B : ℝ, ∀ᶠ u in 𝓝 c, ‖dslope (T x) c u‖ ≤ B := fun x =>
    ⟨‖dslope (T x) c c‖ + 1, ((hds x).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  choose B hB using hb
  obtain ⟨B0, hB0⟩ := (Set.finite_range B).bddAbove
  have hall : ∀ᶠ u in 𝓝 c, ∀ x : G, ‖dslope (T x) c u‖ ≤ B x := eventually_all.2 hB
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨f1, ⟨fun u0 hu0 x => ?_, k, |B0| + |C| / ε, fun u hu x => ?_⟩, fun u _ x => ?_⟩
  · by_cases e : u0 = c
    · subst e
      exact (hds x).congr (Eventually.of_forall fun u => (hgl x u).symm)
    · have hsub : AnalyticAt ℂ (fun u : ℂ => u - c) u0 := analyticAt_id.sub analyticAt_const
      refine ((h1 u0 hu0 x).div hsub (sub_ne_zero.2 e)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds e] with u hu
      simp only [hf1, Pi.div_apply, if_neg (show u ≠ c from hu)]
      split_ifs <;> rfl
  · have hp : (1 : ℝ) ≤ (1 + ‖u‖) ^ k := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg u))
    have hCe : 0 ≤ |C| / ε := by positivity
    have hBa := abs_nonneg B0
    by_cases hd : dist u c < ε
    · have hx : ∃ y : G, f1 u x = dslope (T y) c u := by
        by_cases hre : u.re ≤ c.re
        · exact ⟨x, by rw [← hgl, if_pos hre]⟩
        · exact ⟨(jmp a g c)⁻¹ * x, by rw [← hgl, if_neg hre, mul_inv_cancel_left]⟩
      obtain ⟨y, hy⟩ := hx
      have : ‖f1 u x‖ ≤ |B0| := by
        rw [hy]; exact ((hball hd y).trans (hB0 ⟨y, rfl⟩)).trans (le_abs_self _)
      nlinarith
    · have hd' : ε ≤ ‖u - c‖ := by rw [← dist_eq_norm]; exact not_lt.1 hd
      have hne : u ≠ c := fun e => hd (by rw [e, dist_self]; exact hε)
      have e : ‖f1 u x‖ = ‖f u x‖ / ‖u - c‖ := by simp only [hf1, if_neg hne, norm_div]
      have e2 : ‖f u x‖ ≤ |C| * (1 + ‖u‖) ^ k :=
        (h2 u hu x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have e3 : ‖f u x‖ / ‖u - c‖ ≤ |C| * (1 + ‖u‖) ^ k / ε := div_le_div₀ (by positivity) e2 hε hd'
      rw [e]
      have e4 : |C| * (1 + ‖u‖) ^ k / ε = |C| / ε * (1 + ‖u‖) ^ k := by ring
      nlinarith
  · by_cases e : u = c
    · rw [e, sub_self, zero_mul, h0]
    · simp only [hf1, if_neg e]
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 e)]

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
