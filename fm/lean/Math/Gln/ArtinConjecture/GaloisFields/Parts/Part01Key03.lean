import Mathlib
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set

noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

def cv (μ : Measure G) (e ψ : G → ℂ) (g : G) : ℂ := ∫ h, e h * ψ (h⁻¹ * g) ∂μ

theorem mem_K {U S : Set G} {g h : G} (hg : g ∈ U) (hs : h⁻¹ * g ∈ S) :
    h ∈ (fun q : G × G => q.1 * q.2⁻¹) '' (U ×ˢ S) :=
  ⟨(g, h⁻¹ * g), ⟨hg, hs⟩, by simp⟩

theorem isCompact_K {U S : Set G} (hU : IsCompact U) (hS : IsCompact S) :
    IsCompact ((fun q : G × G => q.1 * q.2⁻¹) '' (U ×ˢ S)) :=
  (hU.prod hS).image (by fun_prop)

theorem norm_convolutionIntegrand_le_indicator {e ψ : G → ℂ} {M : ℝ} (hM : ∀ y, ‖ψ y‖ ≤ M) {U : Set G} {g : G} (hg : g ∈ U) (h : G) :
    ‖e h * ψ (h⁻¹ * g)‖ ≤ ((fun q : G × G => q.1 * q.2⁻¹) '' (U ×ˢ tsupport ψ)).indicator (fun h => M * ‖e h‖) h := by
  by_cases hs : h⁻¹ * g ∈ tsupport ψ
  · rw [indicator_of_mem (mem_K hg hs), norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · have : ψ (h⁻¹ * g) = 0 := image_eq_zero_of_notMem_tsupport hs
    rw [this, mul_zero, norm_zero]
    by_cases hk : h ∈ (fun q : G × G => q.1 * q.2⁻¹) '' (U ×ˢ tsupport ψ)
    · rw [indicator_of_mem hk]
      exact mul_nonneg (le_trans (norm_nonneg _) (hM 1)) (norm_nonneg _)
    · rw [indicator_of_notMem hk]

theorem bound_int {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {e : G → ℂ} (he : LocallyIntegrable e μ) (M : ℝ)
    {K : Set G} (hK : IsCompact K) : Integrable (K.indicator (fun h => M * ‖e h‖)) μ := by
  rw [integrable_indicator_iff hK.measurableSet]
  exact ((he.integrableOn_isCompact hK).norm.const_mul M)

theorem aestronglyMeasurable_convolutionIntegrand {μ : Measure G} {e ψ : G → ℂ} (he : LocallyIntegrable e μ) (hψ : Continuous ψ) (g : G) :
    AEStronglyMeasurable (fun h => e h * ψ (h⁻¹ * g)) μ :=
  he.aestronglyMeasurable.mul (by fun_prop : Continuous fun h => ψ (h⁻¹ * g)).aestronglyMeasurable

theorem integrable_convolution_integrand₂ {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {e ψ : G → ℂ} (he : LocallyIntegrable e μ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (g : G) : Integrable (fun h => e h * ψ (h⁻¹ * g)) μ := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hc
  refine (bound_int he M (isCompact_K (isCompact_singleton (x := g)) hc)).mono' (aestronglyMeasurable_convolutionIntegrand he hψ g) ?_
  exact Eventually.of_forall fun h => norm_convolutionIntegrand_le_indicator hM (mem_singleton g) h

theorem continuous_convolution_of_locallyIntegrable {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {e ψ : G → ℂ} (he : LocallyIntegrable e μ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) : Continuous (cv μ e ψ) := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hc
  rw [continuous_iff_continuousAt]
  intro g0
  obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds g0
  refine continuousAt_of_dominated (Eventually.of_forall fun g => aestronglyMeasurable_convolutionIntegrand he hψ g) ?_
    (bound_int he M (isCompact_K hUc hc)) (Eventually.of_forall fun h => by fun_prop)
  filter_upwards [hU] with g hg
  exact Eventually.of_forall fun h => norm_convolutionIntegrand_le_indicator hM hg h

theorem p_zero {p : ℝ → G} (hp : ∀ s t, p (s + t) = p s * p t) : p 0 = 1 := by
  have h := hp 0 0
  rw [add_zero] at h
  exact mul_left_cancel (a := p 0) (by rw [mul_one]; exact h.symm)

theorem hasDerivAt_convolution_along_flow {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {e ψ ψ' : G → ℂ} (he : LocallyIntegrable e μ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hψ' : Continuous ψ') (hc' : HasCompactSupport ψ') {p : ℝ → G}
    (hpc : Continuous p) (hp : ∀ s t, p (s + t) = p s * p t) (hd : ∀ y, HasDerivAt (fun t => ψ (y * p t)) (ψ' y) 0)
    (g : G) : HasDerivAt (fun t => cv μ e ψ (g * p t)) (cv μ e ψ' g) 0 := by
  have hp0 := p_zero hp
  have hd' : ∀ y t0, HasDerivAt (fun t => ψ (y * p t)) (ψ' (y * p t0)) t0 := by
    intro y t0
    have h3 : HasDerivAt (fun t => ψ (y * p t0 * p (t - t0))) (ψ' (y * p t0)) t0 :=
      HasDerivAt.comp_sub_const (f := fun t => ψ (y * p t0 * p t)) t0 t0 (by simpa using hd (y * p t0))
    have heq : (fun t => ψ (y * p t0 * p (t - t0))) = fun t => ψ (y * p t) :=
      funext fun t => by rw [mul_assoc, ← hp, add_sub_cancel]
    rw [heq] at h3
    exact h3
  obtain ⟨M, hM⟩ := hψ'.bounded_above_of_compact_support hc'
  have hU : IsCompact ((fun t => g * p t) '' Metric.closedBall (0:ℝ) 1) :=
    (isCompact_closedBall 0 1).image (by fun_prop)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t h => e h * ψ (h⁻¹ * (g * p t))) (F' := fun t h => e h * ψ' (h⁻¹ * (g * p t)))
    (x₀ := 0) (s := Metric.ball (0:ℝ) 1) (Metric.ball_mem_nhds 0 one_pos) (Eventually.of_forall fun t => aestronglyMeasurable_convolutionIntegrand he hψ _) (integrable_convolution_integrand₂ he hψ hc _)
    (aestronglyMeasurable_convolutionIntegrand he hψ' _)
    (Eventually.of_forall fun h t ht => norm_convolutionIntegrand_le_indicator hM (U := (fun t => g * p t) '' Metric.closedBall (0:ℝ) 1)
      (mem_image_of_mem _ (Metric.ball_subset_closedBall ht)) h)
    (bound_int he M (isCompact_K hU hc')) (Eventually.of_forall fun h t ht => by
      have := (hd' (h⁻¹ * g) t).const_mul (e h)
      simpa [mul_assoc] using this)
  simpa [cv, hp0] using key.2

theorem tsupport_deriv {ψ : G → ℂ} {p : ℝ → G} (hpc : Continuous p) (hp0 : p 0 = 1) :
    tsupport (fun y => deriv (fun t => ψ (y * p t)) 0) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro y hy
  by_contra hn
  apply hy
  have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
  have hev : (fun t => ψ (y * p t)) =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℂ) := by
    have hc : ContinuousAt (fun t => y * p t) 0 := by fun_prop
    have : (fun t => y * p t) 0 ∈ (tsupport ψ)ᶜ := by simpa [hp0] using hn
    filter_upwards [hc.preimage_mem_nhds (hopen.mem_nhds this)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  show deriv (fun t => ψ (y * p t)) 0 = 0
  rw [hev.deriv_eq]
  simp
end ArtinGaloisProofs.BoundedMeasurableKey
