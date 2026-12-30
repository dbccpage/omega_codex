import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Metric

theorem differentiableAt_of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {g : I → ℂ → ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hg : ∀ᶠ q in l ×ˢ 𝓝 z, DifferentiableAt ℂ (g q.1) q.2)
    (hf : ∀ᶠ t in 𝓝 z, ContinuousAt f t ∧ Tendsto (fun q => g q.1 q.2) (l ×ˢ 𝓝 t) (𝓝 (f t))) :
    DifferentiableAt ℂ f z := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hg
  obtain ⟨s, hs, ho, hz⟩ := _root_.eventually_nhds_iff.1 (hQ.and hf)
  refine (TendstoLocallyUniformlyOn.differentiableOn (F := g) (φ := l) ?_
    (hP.mono fun i hi t ht => (hPQ hi (hs t ht).1).differentiableWithinAt) ho).differentiableAt (ho.mem_nhds hz)
  exact ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun t ht =>
    (((hs t ht).2.1.tendsto.comp tendsto_snd).prodMk_nhds (hs t ht).2.2).mono_right (nhds_le_uniformity _)

theorem differentiableAt_of_mul_eq {f A B : ℂ → ℂ} {r : ℝ} (hA : DifferentiableOn ℂ A (ball 0 r))
    (hB : DifferentiableOn ℂ B (ball 0 r)) (h0 : B 0 ≠ 0) (h : ∀ t ∈ ball 0 r, f t * B t = A t) {z : ℂ}
    (hz : z ∈ ball 0 r) (hf : ContinuousAt f z) : DifferentiableAt ℂ f z := by
  replace hB := hB.analyticOnNhd isOpen_ball
  refine ((((hA.analyticOnNhd isOpen_ball z hz).meromorphicAt.div (hB z hz).meromorphicAt).congr ?_).analyticAt
    hf).differentiableAt
  have : ∀ᶠ t in 𝓝[≠] z, B t ≠ 0 := not_frequently.1 fun h => h0 <|
    hB.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected hz h
      (mem_ball_self (pos_of_mem_ball hz))
  filter_upwards [this, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with t h₁ h₂
  simp [← h t h₂, h₁]

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
