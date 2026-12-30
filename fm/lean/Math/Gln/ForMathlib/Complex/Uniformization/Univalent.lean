import Gln.ForMathlib.Complex.Holomorphic.Montel

open Complex Filter Function Set Topology

theorem Filter.le_map_nhdsNE {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {g : X → E}
    {x : X} (isOpen : 𝓝 (g x) ≤ map g (𝓝 x)) :
    𝓝[≠] g x ≤ map g (𝓝[≠] x) :=
  fun _ hO ↦ eventually_nhdsWithin_iff.2 <|
    isOpen ((eventually_nhdsWithin_iff.1 hO).mono fun _ mem ne ↦ mem (ne_of_apply_ne g ne))

theorem AnalyticAt.deriv_ne_zero_of_injOn {χ : ℂ → ℂ} {z : ℂ} (hχ : AnalyticAt ℂ χ z)
    {N : Set ℂ} (hN : N ∈ 𝓝 z) (injective : InjOn χ N) : deriv χ z ≠ 0 := by
  let g := Function.invFunOn χ N
  have inverse : g ∘ χ =ᶠ[𝓝 z] id := eventually_of_mem hN injective.leftInvOn_invFunOn
  have varies : ¬∀ᶠ x in 𝓝 z, χ x = χ z := fun eq ↦ by
    simpa [Function.comp_def] using (inverse.symm.trans (EventuallyEq.fun_comp eq g)).deriv_eq
  have onto : 𝓝 (χ z) ≤ map χ (𝓝 z) :=
    hχ.eventually_constant_or_nhds_le_map_nhds.resolve_left varies
  have regular : ∀ᶠ x in 𝓝[≠] z, deriv χ x ≠ 0 :=
    hχ.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun zero ↦ varies <| by
      simpa [analyticOrderAt_eq_top.2 zero, analyticOrderAt_eq_top, sub_eq_zero] using
        hχ.analyticOrderAt_deriv_add_one.symm
  have continuous : ContinuousAt g (χ z) :=
    .mono_left (tendsto_map' (continuousAt_id.congr inverse.symm)) onto
  have off : ∀ᶠ x in 𝓝[≠] z, DifferentiableAt ℂ g (χ x) := by
    filter_upwards [regular, nhdsWithin_le_nhds hχ.eventually_analyticAt,
      nhdsWithin_le_nhds inverse.eventuallyEq_nhds] with x regular hx eq
    exact ((analyticAt_comp_iff_of_deriv_ne_zero hx regular).1
      (analyticAt_id.congr (.symm eq))).differentiableAt
  have hg : AnalyticAt ℂ g (χ z) := analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (le_map_nhdsNE onto off) continuous
  intro zero
  simpa [deriv_comp z hg.differentiableAt hχ.differentiableAt, zero] using inverse.deriv_eq
