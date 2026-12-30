import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.BoundAndConvergence
set_option autoImplicit false
set_option maxHeartbeats 800000
open Complex Filter Metric Function
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces

theorem schwarz_n (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (n : ℕ) (C : ℝ)
    (hC : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖φ z - 1‖ ≤ C * ‖z‖ ^ (n + 1)) (R S : ℝ) (hR : 1 ≤ R)
    (hS : ∀ z : ℂ, ‖z‖ = R → ‖φ z‖ ≤ S) : ‖φ 1 - 1‖ ≤ (S + 1) / R ^ (n + 1) := by
  set G : ℂ → ℂ := fun z => (φ z - 1) / z ^ (n + 1) with hG
  have hGd : DifferentiableOn ℂ G (ball (0 : ℂ) (R + 1) \ {0}) := fun z hz =>
    (((hφ z).sub_const 1).div (differentiableAt_pow (n + 1))
      (pow_ne_zero _ (by simpa using hz.2))).differentiableWithinAt
  obtain ⟨S2, hS2⟩ : ∃ S2, ∀ z ∈ closedBall (0 : ℂ) (R + 1), ‖φ z‖ ≤ S2 :=
    (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hb : BddAbove (norm ∘ G '' (ball (0 : ℂ) (R + 1) \ {0})) := by
    refine ⟨max C (S2 + 1), ?_⟩
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hz0 : z ≠ 0 := by simpa using hz2
    have hn : 0 < ‖z‖ ^ (n + 1) := pow_pos (norm_pos_iff.2 hz0) _
    simp only [comp_apply, hG, norm_div, norm_pow]
    by_cases h1 : ‖z‖ ≤ 1
    · rw [div_le_iff₀ hn]
      exact (hC z h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le)
    · push Not at h1
      have h3 : 1 ≤ ‖z‖ ^ (n + 1) := one_le_pow₀ h1.le
      have h4 : ‖φ z - 1‖ ≤ S2 + 1 := by
        have := hS2 z (ball_subset_closedBall hz1)
        refine (norm_sub_le _ _).trans ?_
        simpa using this
      rw [div_le_iff₀ hn]
      calc ‖φ z - 1‖ ≤ S2 + 1 := h4
        _ ≤ max C (S2 + 1) := le_max_right _ _
        _ ≤ max C (S2 + 1) * ‖z‖ ^ (n + 1) := le_mul_of_one_le_right
            ((le_max_right _ _).trans' (by linarith [norm_nonneg (φ z - 1)])) h3
  have hG' := differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0 : ℂ) (by linarith)) hGd hb
  have hR0 : R ≠ 0 := by linarith
  have hcl : DiffContOnCl ℂ (update G 0 (limUnder (𝓝[≠] (0 : ℂ)) G)) (ball (0 : ℂ) R) := by
    refine DifferentiableOn.diffContOnCl (hG'.mono ?_)
    rw [closure_ball (0 : ℂ) hR0]
    exact closedBall_subset_ball (by linarith)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl
    (C := (S + 1) / R ^ (n + 1)) (z := 1) ?_ (by rw [closure_ball (0 : ℂ) hR0]; simpa using hR)
  · rw [update_of_ne one_ne_zero] at hmax
    simpa [hG] using hmax
  · intro z hz
    rw [frontier_ball (0 : ℂ) hR0, mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    rw [update_of_ne hz0]
    simp only [hG, norm_div, norm_pow, hz]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
    simpa using hS z hz

end ArtinGaloisProofs.FactorizationOverPlaces
