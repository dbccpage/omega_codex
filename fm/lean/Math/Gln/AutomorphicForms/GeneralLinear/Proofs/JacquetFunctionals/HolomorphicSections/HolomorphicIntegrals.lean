import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicSectionIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : St_hint := by
  intro X _ ν F b s₀ ε hε hb hmeas hdiff hbd
  have hsub : ∀ s ∈ Metric.ball s₀ (ε / 2), Metric.closedBall s (ε / 4) ⊆ Metric.ball s₀ ε := by
    intro s hs z hz
    rw [Metric.mem_ball] at hs ⊢
    rw [Metric.mem_closedBall] at hz
    calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle _ _ _
      _ < ε := by linarith
  have hs₀ : s₀ ∈ Metric.ball s₀ ε := Metric.mem_ball_self hε
  have hD : ∀ x, ∀ s ∈ Metric.ball s₀ (ε / 2), HasDerivAt (F x) (deriv (F x) s) s := by
    intro x s hs
    have hs' : s ∈ Metric.ball s₀ ε := hsub s hs (Metric.mem_closedBall_self (by linarith))
    exact ((hdiff x).differentiableAt (Metric.isOpen_ball.mem_nhds hs')).hasDerivAt
  have hB : ∀ x, ∀ s ∈ Metric.ball s₀ (ε / 2), ‖deriv (F x) s‖ ≤ b x / (ε / 4) := by
    intro x s hs
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
    · exact ((hdiff x).mono (hsub s hs)).diffContOnCl_ball subset_rfl
    · intro z hz
      exact hbd x z (hsub s hs (Metric.sphere_subset_closedBall hz))
  set h : ℕ → ℂ := fun k => ((ε / 2 * (1 / ((k : ℝ) + 1)) : ℝ) : ℂ) with hh
  have hh0 : ∀ k, h k ≠ 0 := by
    intro k
    simp only [hh]
    have : (0 : ℝ) < ε / 2 * (1 / ((k : ℝ) + 1)) := by positivity
    exact_mod_cast this.ne'
  have hhb : ∀ k, s₀ + h k ∈ Metric.ball s₀ ε := by
    intro k
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simp only [hh, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [abs_of_pos (by positivity)]
    nlinarith
  have hht : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hh0⟩
    have : Tendsto (fun k : ℕ => ε / 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (ε / 2 * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at this
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
    rw [Complex.ofReal_zero] at h2
    exact h2
  have hM : AEStronglyMeasurable (fun x => deriv (F x) s₀) ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k x => (h k)⁻¹ • (F x (s₀ + h k) - F x s₀)) (fun k => ?_) (Filter.Eventually.of_forall fun x => ?_)
    · exact AEStronglyMeasurable.const_smul (f := fun x => F x (s₀ + h k) - F x s₀) ((hmeas _ (hhb k)).sub (hmeas _ hs₀)) ((h k)⁻¹)
    · exact (hD x s₀ (Metric.mem_ball_self (by linarith))).tendsto_slope_zero.comp hht
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun s x => F x s) (F' := fun s x => deriv (F x) s) (x₀ := s₀)
    (bound := fun x => b x / (ε / 4)) (Metric.ball_mem_nhds s₀ (by linarith : 0 < ε / 2))
    (by filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs using hmeas s hs)
    (hb.mono' (hmeas s₀ hs₀) (Filter.Eventually.of_forall fun x => hbd x s₀ hs₀)) hM
    (Filter.Eventually.of_forall fun x s hs => hB x s hs) (hb.div_const _) (Filter.Eventually.of_forall fun x s hs => hD x s hs)
  exact this.2.differentiableAt

end GeneralLinearForms.Proofs₂.HolomorphicSectionIntegrals
