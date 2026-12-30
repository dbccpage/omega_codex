import Gln.ArtinConjecture.GaloisFields.Analysis.HolomorphicSmooth.CauchyDirectionalDerivative
set_option autoImplicit false
open Metric Filter Topology MeasureTheory Complex

namespace ArtinGaloisProofs.z6holo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem fderiv_apply_differentiableOn {f : E → ℂ} {s : Set E} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (v : E) :
    DifferentiableOn ℂ (fun x => fderiv ℂ f x v) s := by
  intro x0 hx0
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [map_zero]; exact differentiableWithinAt_const _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs x0 hx0
  set δ := ε / 5 with hδ
  have hδ0 : 0 < δ := by positivity
  have hK : closedBall x0 (4 * δ) ⊆ s := fun y hy => hball (by
    rw [mem_closedBall] at hy; rw [mem_ball]; linarith)
  have hball2 : ball x0 (2 * δ) ⊆ s := fun y hy => hball (ball_subset_ball (by linarith) hy)
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨C, hC⟩ := (isCompact_closedBall x0 (4 * δ)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hK)
  have h4 : ∀ z ∈ ball x0 (2 * (2 * δ)), z ∈ closedBall x0 (4 * δ) := fun z hz => by
    rw [mem_ball] at hz; rw [mem_closedBall]; linarith
  have hD : ∀ y ∈ ball x0 (2 * δ), ‖fderiv ℂ f y‖ ≤ C / (2 * δ) := fun y hy =>
    ArtinGaloisProofs.ThetaSmoothness.cauchy_fderiv (by positivity) (hf.mono fun z hz => hK (h4 z hz))
      (fun z hz => hC z (h4 z hz)) hy
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set r := δ / ‖v‖ with hr
  have hr0 : 0 < r := div_pos hδ0 hvn
  have hmem : ∀ x ∈ ball x0 δ, ∀ z : ℂ, ‖z‖ ≤ r → x + z • v ∈ ball x0 (2 * δ) := by
    intro x hx z hz
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have h1 : ‖z • v‖ ≤ δ := by
      rw [norm_smul]
      calc ‖z‖ * ‖v‖ ≤ r * ‖v‖ := by gcongr
        _ = δ := by rw [hr]; field_simp
    calc ‖x + z • v - x0‖ = ‖(x - x0) + z • v‖ := by congr 1; abel
      _ ≤ ‖x - x0‖ + ‖z • v‖ := norm_add_le _ _
      _ < 2 * δ := by linarith
  have hmemθ : ∀ x ∈ ball x0 δ, ∀ θ : ℝ, x + circleMap 0 r θ • v ∈ ball x0 (2 * δ) :=
    fun x hx θ => hmem x hx _ (by rw [norm_circleMap_zero, abs_of_pos hr0])
  set F : E → ℝ → ℂ := fun x θ =>
    deriv (circleMap 0 r) θ • (((circleMap 0 r θ - 0) ^ 2)⁻¹ • f (x + circleMap 0 r θ • v))
    with hFdef
  set F' : E → ℝ → (E →L[ℂ] ℂ) := fun x θ =>
    deriv (circleMap 0 r) θ • ((circleMap 0 r θ - 0) ^ 2)⁻¹ • fderiv ℂ f (x + circleMap 0 r θ • v)
    with hF'def
  have hinv : Continuous fun θ : ℝ => ((circleMap 0 r θ - 0) ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ =>
      pow_ne_zero 2 (sub_ne_zero.2 (circleMap_ne_center hr0.ne'))
  have hcont : ∀ x ∈ ball x0 δ, Continuous (F x) := by
    intro x hx
    have hc1 : Continuous fun θ : ℝ => f (x + circleMap 0 r θ • v) :=
      hf.continuousOn.comp_continuous (by fun_prop) fun θ => hball2 (hmemθ x hx θ)
    have hd : (fun θ : ℝ => deriv (circleMap 0 r) θ) = fun θ => circleMap 0 r θ * I :=
      funext fun θ => deriv_circleMap 0 r θ
    have hd' : Continuous fun θ : ℝ => deriv (circleMap 0 r) θ := by rw [hd]; fun_prop
    exact hd'.smul (hinv.smul hc1)
  have hF_meas : ∀ᶠ x in 𝓝 x0, AEStronglyMeasurable (F x)
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    eventually_of_mem (ball_mem_nhds x0 hδ0) fun x hx => (hcont x hx).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x0) volume 0 (2 * Real.pi) :=
    (hcont x0 (mem_ball_self hδ0)).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' x0) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    borelize E
    have hm : Measurable fun θ : ℝ => fderiv ℂ f (x0 + circleMap 0 r θ • v) :=
      (measurable_fderiv ℂ f).comp (by fun_prop : Continuous fun θ : ℝ => x0 + circleMap 0 r θ • v).measurable
    have hd : (fun θ : ℝ => deriv (circleMap 0 r) θ) = fun θ => circleMap 0 r θ * I :=
      funext fun θ => deriv_circleMap 0 r θ
    have hd' : Continuous fun θ : ℝ => deriv (circleMap 0 r) θ := by rw [hd]; fun_prop
    exact hd'.aestronglyMeasurable.smul (hinv.aestronglyMeasurable.smul hm.aestronglyMeasurable)
  set M : ℝ := r * ((r ^ 2)⁻¹ * (C / (2 * δ))) with hM
  have h_bound : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ x ∈ ball x0 δ, ‖F' x θ‖ ≤ M := by
    refine Filter.Eventually.of_forall fun θ _ x hx => ?_
    simp only [hF'def, norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
      sub_zero, norm_inv, norm_pow, abs_of_pos hr0]
    rw [hM]
    gcongr
    exact hD _ (hmemθ x hx θ)
  have h_diff : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ x ∈ ball x0 δ, HasFDerivAt (fun y => F y θ) (F' x θ) x := by
    refine Filter.Eventually.of_forall fun θ _ x hx => ?_
    have h0 : HasFDerivAt f (fderiv ℂ f (x + circleMap 0 r θ • v)) (x + circleMap 0 r θ • v) :=
      (hf.differentiableAt (hs.mem_nhds (hball2 (hmemθ x hx θ)))).hasFDerivAt
    have hadd : HasFDerivAt (fun y : E => y + circleMap 0 r θ • v) (ContinuousLinearMap.id ℂ E) x :=
      (hasFDerivAt_id x).add_const _
    have h1 := HasFDerivAt.comp (g := f) x h0 hadd
    rw [ContinuousLinearMap.comp_id] at h1
    have h2 := (h1.const_smul (((circleMap 0 r θ - 0) ^ 2)⁻¹)).const_smul (deriv (circleMap 0 r) θ)
    exact h2
  have hderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (ball_mem_nhds x0 hδ0) hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have hG : DifferentiableAt ℂ
      (fun x => (2 * Real.pi * I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, F x θ) x0 :=
    hderiv.differentiableAt.const_smul ((2 * Real.pi * I : ℂ)⁻¹)
  have heq : (fun x => fderiv ℂ f x v) =ᶠ[𝓝 x0]
      fun x => (2 * Real.pi * I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, F x θ :=
    eventually_of_mem (ball_mem_nhds x0 hδ0) fun x hx =>
      line_repr hs hf hr0 fun z hz => hball2 (hmem x hx z hz)
  exact (hG.congr_of_eventuallyEq heq).differentiableWithinAt

end ArtinGaloisProofs.z6holo
