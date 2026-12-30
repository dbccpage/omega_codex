import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.Statement

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.AnnulusSplitting
open Metric MeasureTheory
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem sa_par (c : ℝ → ℂ) (g : ℝ → E) (hc : Continuous c) (hg : Continuous g) (B d a b : ℝ) (z0 : ℂ)
    (hB : ∀ t : ℝ, ‖g t‖ ≤ B) (hd : 0 < d) (hdist : ∀ x ∈ ball z0 d, ∀ t : ℝ, d ≤ ‖c t - x‖) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ t in a..b, (c t - z)⁻¹ • g t) z0 := by
  have hne : ∀ x ∈ ball z0 d, ∀ t : ℝ, c t - x ≠ 0 := fun x hx t h => by
    have := hdist x hx t
    rw [h, norm_zero] at this
    linarith
  have hcont : ∀ x ∈ ball z0 d, Continuous fun t : ℝ => (c t - x)⁻¹ • g t := fun x hx =>
    ((hc.sub continuous_const).inv₀ (hne x hx)).smul hg
  have hcont' : Continuous fun t : ℝ => ((c t - z0) ^ 2)⁻¹ • g t :=
    (((hc.sub continuous_const).pow 2).inv₀ fun t => pow_ne_zero 2 (hne z0 (mem_ball_self hd) t)).smul hg
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (z : ℂ) (t : ℝ) => (c t - z)⁻¹ • g t)
    (F' := fun (z : ℂ) (t : ℝ) => ((c t - z) ^ 2)⁻¹ • g t) (bound := fun _ : ℝ => (d ^ 2)⁻¹ * B)
    (ball_mem_nhds z0 hd) ?_ ((hcont z0 (mem_ball_self hd)).intervalIntegrable a b)
    hcont'.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2.differentiableAt
  · filter_upwards [ball_mem_nhds z0 hd] with x hx using (hcont x hx).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t _ x hx => ?_
    rw [norm_smul, norm_inv, norm_pow]
    refine mul_le_mul ?_ (hB t) (norm_nonneg _) (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le (hdist x hx t) 2)
  · refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have h1 : HasDerivAt (fun z : ℂ => (c t - z)⁻¹) (((c t - x) ^ 2)⁻¹) x := by
      have h2 := ((hasDerivAt_id x).const_sub (c t)).fun_inv (hne x hx t)
      simpa using h2
    exact h1.smul_const (g t)

def saI (ρ : ℝ) (f : ℂ → E) (z : ℂ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, ρ), (w - z)⁻¹ • f w

theorem sa_dist (ρ : ℝ) (w z : ℂ) (hw : w ∈ sphere (0 : ℂ) ρ) : |‖z‖ - ρ| ≤ ‖w - z‖ := by
  have h : ‖w‖ = ρ := by simpa using hw
  rw [← h, norm_sub_rev]
  exact abs_norm_sub_norm_le z w

theorem sa_diff (ρ C : ℝ) (f : ℂ → E) (hρ : 0 ≤ ρ) (hf : ContinuousOn f (sphere 0 ρ))
    (hC : ∀ w ∈ sphere (0 : ℂ) ρ, ‖f w‖ ≤ C) (z0 : ℂ) (hz : ‖z0‖ ≠ ρ) :
    DifferentiableAt ℂ (saI ρ f) z0 := by
  have hd : 0 < |‖z0‖ - ρ| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hz))
  have hg : Continuous fun t : ℝ => (circleMap 0 ρ t * Complex.I) • f (circleMap 0 ρ t) :=
    ((continuous_circleMap 0 ρ).mul continuous_const).smul
      (hf.comp_continuous (continuous_circleMap 0 ρ) (circleMap_mem_sphere 0 hρ))
  have h := sa_par (circleMap 0 ρ) _ (continuous_circleMap 0 ρ) hg (ρ * C) (|‖z0‖ - ρ| / 2) 0
    (2 * Real.pi) z0 (fun t => by
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hρ]
      exact mul_le_mul_of_nonneg_left (hC _ (circleMap_mem_sphere 0 hρ t)) hρ) hd (fun x hx t => by
      have h1 := sa_dist ρ _ z0 (circleMap_mem_sphere 0 hρ t)
      have h2 : ‖x - z0‖ < |‖z0‖ - ρ| / 2 := by simpa [dist_eq_norm] using hx
      have h3 : ‖circleMap 0 ρ t - z0‖ ≤ ‖circleMap 0 ρ t - x‖ + ‖x - z0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith)
  have he : saI ρ f = fun z : ℂ => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      (circleMap 0 ρ t - z)⁻¹ • (circleMap 0 ρ t * Complex.I) • f (circleMap 0 ρ t) := by
    funext z
    simp only [saI, circleIntegral, deriv_circleMap]
    congr 2
    funext t
    exact smul_comm _ _ _
  rw [he]
  exact h.fun_const_smul _

theorem sa_bound (ρ C d : ℝ) (f : ℂ → E) (hρ : 0 ≤ ρ) (hd : 0 < d)
    (hC : ∀ w ∈ sphere (0 : ℂ) ρ, ‖f w‖ ≤ C) (z : ℂ) (hz : d ≤ |‖z‖ - ρ|) :
    ‖saI ρ f z‖ ≤ ρ * (d⁻¹ * C) := by
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ fun w hw => ?_
  rw [norm_smul, norm_inv]
  exact mul_le_mul (inv_anti₀ hd (hz.trans (sa_dist ρ w z hw))) (hC w hw) (norm_nonneg _) (by positivity)

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.AnnulusSplitting
