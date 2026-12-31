import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BorelEquivariantFunctionals

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetJointContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : JointContinuityOfEntireFamily := by
  intro X _ Φ hd hc hb
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, x₀⟩
  obtain ⟨M, hM⟩ := hb s₀ x₀
  have hM' : {p : ℂ × X | ‖Φ p.1 p.2‖ ≤ M} ∈ 𝓝 s₀ ×ˢ 𝓝 x₀ := by rw [← nhds_prod_eq]; exact hM
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hM'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hbd : ∀ x ∈ V, ∀ s ∈ Metric.ball s₀ ε, ‖Φ s x‖ ≤ M := fun x hx s hs => hUV (Set.mk_mem_prod (hball hs) hx)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbd x₀ (mem_of_mem_nhds hV) s₀ (Metric.mem_ball_self hε))
  have hlip : ∀ x ∈ V, ∀ s ∈ Metric.ball s₀ (ε / 4), ‖Φ s x - Φ s₀ x‖ ≤ M / (ε / 4) * ‖s - s₀‖ := by
    intro x hx s hs
    have hder : ∀ z ∈ Metric.ball s₀ (ε / 4), ‖deriv (fun s => Φ s x) z‖ ≤ M / (ε / 4) := by
      intro z hz
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) (hd x).diffContOnCl ?_
      intro w hw
      refine hbd x hx w ?_
      rw [Metric.mem_ball] at hz ⊢
      rw [Metric.mem_sphere] at hw
      calc dist w s₀ ≤ dist w z + dist z s₀ := dist_triangle _ _ _
        _ < ε := by linarith
    exact (convex_ball s₀ (ε / 4)).norm_image_sub_le_of_norm_deriv_le (fun z _ => (hd x).differentiableAt) hder (Metric.mem_ball_self (by linarith)) hs
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  have h1 : ∀ᶠ p : ℂ × X in 𝓝 (s₀, x₀), p.2 ∈ V ∧ dist (Φ s₀ p.2) (Φ s₀ x₀) < η / 2 := by
    have a1 : ∀ᶠ x in 𝓝 x₀, x ∈ V ∧ dist (Φ s₀ x) (Φ s₀ x₀) < η / 2 :=
      (Filter.eventually_of_mem hV fun x hx => hx).and (Metric.tendsto_nhds.mp (hc s₀).continuousAt (η / 2) (by linarith))
    exact (continuous_snd.tendsto (s₀, x₀)).eventually a1
  set δ : ℝ := min (ε / 4) (η / 2 / (M / (ε / 4) + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have h2 : ∀ᶠ p : ℂ × X in 𝓝 (s₀, x₀), p.1 ∈ Metric.ball s₀ δ := (continuous_fst.tendsto (s₀, x₀)).eventually (Metric.ball_mem_nhds s₀ hδ0)
  filter_upwards [h1, h2] with p hp1 hp2
  have hs4 : p.1 ∈ Metric.ball s₀ (ε / 4) := Metric.ball_subset_ball (min_le_left _ _) hp2
  have a := hlip p.2 hp1.1 p.1 hs4
  have hn : ‖p.1 - s₀‖ < η / 2 / (M / (ε / 4) + 1) := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le (Metric.mem_ball.mp hp2) (min_le_right _ _)
  have hK : 0 ≤ M / (ε / 4) := by positivity
  have b : M / (ε / 4) * ‖p.1 - s₀‖ < η / 2 := by
    have h3 : (M / (ε / 4) + 1) * ‖p.1 - s₀‖ < η / 2 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hn
    nlinarith [norm_nonneg (p.1 - s₀)]
  calc dist (Φ p.1 p.2) (Φ s₀ x₀) ≤ dist (Φ p.1 p.2) (Φ s₀ p.2) + dist (Φ s₀ p.2) (Φ s₀ x₀) := dist_triangle _ _ _
    _ < η := by rw [dist_eq_norm (Φ p.1 p.2)]; linarith [hp1.2]

end GeneralLinearForms.Proofs₂.JacquetJointContinuity
