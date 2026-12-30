import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.AnnulusSplitting.CircleCauchyIntegral

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.AnnulusSplitting
open Metric MeasureTheory
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem sa_circ (ρ : ℝ) (f : ℂ → E) (hρ : 0 ≤ ρ) (hf : ContinuousOn f (sphere 0 ρ)) (z : ℂ) (hz : ‖z‖ ≠ ρ) :
    (∮ w in C(0, ρ), dslope f z w) =
      (∮ w in C(0, ρ), (w - z)⁻¹ • f w) - (∮ w in C(0, ρ), (w - z)⁻¹) • f z := by
  have hne : ∀ w ∈ sphere (0 : ℂ) ρ, w ≠ z := fun w hw h => hz (by rw [← h]; simpa using hw)
  have hFeq : Set.EqOn (dslope f z) (fun w : ℂ => (w - z)⁻¹ • f w - (w - z)⁻¹ • f z) (sphere 0 ρ) :=
    fun w hw => by
      rw [dslope_of_ne f (hne w hw), slope_def_module, smul_sub]
  have hc' : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (sphere 0 ρ) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun w hw => sub_ne_zero.2 (hne w hw)
  rw [circleIntegral.integral_congr hρ hFeq, ← circleIntegral.integral_smul_const]
  exact circleIntegral.integral_sub ((hc'.smul hf).circleIntegrable hρ)
    ((hc'.smul continuousOn_const).circleIntegrable hρ)

theorem sa_jump (U : Set ℂ) (a b : ℝ) (f : ℂ → E) (ha : 0 < a) (hU : IsOpen U)
    (hsub : ∀ w : ℂ, a ≤ ‖w‖ → ‖w‖ ≤ b → w ∈ U) (hf : DifferentiableOn ℂ f U) (z : ℂ)
    (h1 : a < ‖z‖) (h2 : ‖z‖ < b) : saI b f z - saI a f z = f z := by
  have hab : a ≤ b := (h1.trans h2).le
  have hb : 0 ≤ b := ha.le.trans hab
  have hD : DifferentiableOn ℂ (dslope f z) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds (hsub z h1.le h2.le))).2 hf
  have hI := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := 0) ha hab
    (f := dslope f z) Set.countable_empty
    (hD.continuousOn.mono fun w hw => hsub w (by simpa using hw.2) (by simpa using hw.1))
    (fun w hw => hD.differentiableAt (hU.mem_nhds (hsub w
      (le_of_lt (by simpa using hw.1.2)) (le_of_lt (by simpa using hw.1.1)))))
  have hsa : ContinuousOn f (sphere 0 a) := hf.continuousOn.mono fun w hw => by
    have : ‖w‖ = a := by simpa using hw
    exact hsub w this.ge (this.le.trans hab)
  have hsb : ContinuousOn f (sphere 0 b) := hf.continuousOn.mono fun w hw => by
    have : ‖w‖ = b := by simpa using hw
    exact hsub w (hab.trans this.ge) this.le
  have hne : ∀ w ∈ closedBall (0 : ℂ) a, w - z ≠ 0 := fun w hw h => by
    have h3 : ‖w‖ ≤ a := by simpa using hw
    rw [sub_eq_zero.1 h] at h3
    linarith
  have h0 : (∮ w in C(0, a), (w - z)⁻¹) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable ha.le Set.countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hne)
      fun w hw => (differentiableAt_id.sub_const z).inv (hne w (ball_subset_closedBall hw.1))
  rw [sa_circ b f hb hsb z h2.ne, sa_circ a f ha.le hsa z h1.ne', h0,
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h2), zero_smul, sub_zero,
    sub_eq_iff_eq_add', ← sub_eq_iff_eq_add] at hI
  rw [saI, saI, ← smul_sub, hI, smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.AnnulusSplitting
