import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics

theorem cont_int {Y X : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (π : Measure X) [IsFiniteMeasureOnCompacts π] (Φ : Y → X → ℂ)
    (hΦ : Continuous (Function.uncurry Φ)) (y₀ : Y) (K : Set X) (hK : IsCompact K) (hKm : MeasurableSet K)
    (h0 : ∀ᶠ y in 𝓝 y₀, ∀ v ∉ K, Φ y v = 0) : ContinuousAt (fun y => ∫ v, Φ y v ∂π) y₀ := by
  have hc : ∀ y, Continuous (Φ y) := fun y => hΦ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc y₀).continuousOn
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ v ∈ K, ‖Φ y v‖ < M + 1 := by
    refine hK.eventually_forall_of_forall_eventually fun v hv => ?_
    have : ContinuousAt (fun z : Y × X => ‖Φ z.1 z.2‖) (y₀, v) := hΦ.norm.continuousAt
    exact this.eventually_lt continuousAt_const (by have := hM v hv; simp only; linarith)
  refine continuousAt_of_dominated (bound := K.indicator fun _ => M + 1) (.of_forall fun y => (hc y).aestronglyMeasurable) ?_ ?_
    (.of_forall fun v => (hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt)
  · filter_upwards [h0, h1] with y a b
    refine .of_forall fun v => ?_
    by_cases hv : v ∈ K
    · rw [indicator_of_mem hv]; exact (b v hv).le
    · rw [indicator_of_notMem hv, a v hv, norm_zero]
  · exact (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_lt_top.ne)

theorem int_ne {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (π : Measure X)
    [IsFiniteMeasureOnCompacts π] [π.IsOpenPosMeasure] (h : X → ℂ) (hc : Continuous h) (hs : HasCompactSupport h)
    (hn : ∀ v, 0 ≤ (h v).re) (x : X) (hx : (h x).re ≠ 0) : ∫ v, h v ∂π ≠ 0 := by
  have hi : Integrable h π := hc.integrable_of_hasCompactSupport hs
  have h1 : 0 < ∫ v, (h v).re ∂π :=
    (Complex.continuous_re.comp hc).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hs.comp_left (g := Complex.re) Complex.zero_re) hn hx
  have h2 : ∫ v, (h v).re ∂π = (∫ v, h v ∂π).re := integral_re hi
  intro h3
  rw [h2, h3] at h1
  simp at h1

end GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
