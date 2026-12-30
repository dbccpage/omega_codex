import Mathlib
set_option autoImplicit false
open Matrix Filter Topology MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.ka3

theorem tendsto_recip : Tendsto (fun n : ℕ => (1:ℂ) / ((n:ℂ) + 1)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (fun n => ?_)⟩
  · have h2 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using h2
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact one_div_ne_zero (Nat.cast_add_one_ne_zero n)

theorem diff_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (F : ℂ → X → ℂ) (hd : ∀ x, Differentiable ℂ (fun t => F t x))
    (hm : ∀ t, AEStronglyMeasurable (F t) μ)
    (hb : ∀ R : ℝ, ∃ M : ℝ, ∀ t : ℂ, ‖t‖ ≤ R → ∀ x, ‖F t x‖ ≤ M) :
    Differentiable ℂ (fun t => ∫ x, F t x ∂μ) := by
  intro t0
  obtain ⟨M, hM⟩ := hb (‖t0‖ + 2)
  have hdm : AEStronglyMeasurable (fun x => deriv (fun s => F s x) t0) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) x => ((1 / ((n:ℂ) + 1))⁻¹) • (F (t0 + 1 / ((n:ℂ) + 1)) x - F t0 x)) ?_ ?_
    · intro n; exact ((hm _).sub (hm _)).const_smul ((1 / ((n:ℂ) + 1))⁻¹)
    · refine Eventually.of_forall (fun x => ?_)
      exact ((hd x) t0).hasDerivAt.tendsto_slope_zero.comp tendsto_recip
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (x₀ := t0)
    (s := Metric.ball t0 1) (bound := fun _ => M) (F' := fun t x => deriv (fun s => F s x) t)
    (Metric.ball_mem_nhds t0 one_pos) (Eventually.of_forall hm)
    (Integrable.of_bound (hm t0) M (Eventually.of_forall (fun x => hM t0 (by linarith) x))) hdm
    (Eventually.of_forall (fun a x hx => ?_)) (integrable_const M)
    (Eventually.of_forall (fun a x _ => ((hd a) x).hasDerivAt))
  · exact key.2.differentiableAt
  · have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun s => F s a) (c := x)
      (R := 1) (C := M) one_pos (hd a).diffContOnCl (fun z hz => hM z ?_ a)
    · simpa using h
    · have hx' : dist x t0 < 1 := hx
      have hz' : dist z x = 1 := hz
      have h1 := norm_le_of_mem_closedBall (show z ∈ Metric.closedBall (0:ℂ) (‖t0‖ + 2) by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := dist_triangle z x t0
        have := norm_le_of_mem_closedBall (show x ∈ Metric.closedBall (0:ℂ) (‖t0‖ + 1) by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖x‖ = ‖(x - t0) + t0‖ := by ring_nf
            _ ≤ ‖x - t0‖ + ‖t0‖ := norm_add_le _ _
            _ ≤ _ := by rw [← dist_eq_norm]; linarith)
        calc ‖z‖ = ‖(z - x) + x‖ := by ring_nf
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ _ := by rw [← dist_eq_norm]; simp at this; linarith)
      simpa using h1

theorem const_of_real {G : ℂ → ℂ} (hG : Differentiable ℂ G) (h : ∀ t : ℝ, G t = G 0) (z : ℂ) :
    G z = G 0 := by
  have hA : AnalyticOnNhd ℂ G Set.univ := fun z _ => hG.analyticAt z
  have hC : AnalyticOnNhd ℂ (fun _ => G 0) Set.univ := fun z _ => (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => G 0) z)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0:ℂ), G w = (fun _ => G 0) w := by
    refine tendsto_recip.frequently (Frequently.of_forall (fun n => ?_))
    have := h (1 / ((n:ℝ) + 1))
    simpa using this
  exact hA.eqOn_of_preconnected_of_frequently_eq hC isPreconnected_univ (Set.mem_univ 0) hfreq
    (Set.mem_univ z)

end ArtinGaloisProofs.ka3
