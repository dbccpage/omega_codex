import Gln.ForMathlib.Complex.Holomorphic.ZeroSet

open Complex Filter Metric Set Topology

theorem eventuallyEq_extendFrom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {A : Set X} {f H : X → Y} {c : X} (dense : ∀ᶠ y in 𝓝 c, ∃ᶠ z in 𝓝 y, z ∈ A)
    (continuous : ∀ᶠ z in 𝓝 c, ContinuousAt H z) (eq : ∀ᶠ z in 𝓝 c, z ∈ A → H z = f z) :
    H =ᶠ[𝓝 c] extendFrom A f := by
  filter_upwards [dense, continuous, eq.eventually_nhds] with y often continuous eq
  exact (extendFrom_eq (mem_closure_iff_frequently.2 often)
    (continuous.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_iff.2 eq))).symm

theorem AnalyticOnNhd.exists_eventuallyEq_mul_of_analyticOrderAt_le {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U) (le : ∀ w ∈ U, analyticOrderAt g w ≤ analyticOrderAt f w) :
    ∃ h, AnalyticOnNhd ℂ h U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] g * h := by
  have quotient : MeromorphicOn (f / g) U := hf.meromorphicOn.div hg.meromorphicOn
  have order (w) (hw : w ∈ U) : 0 ≤ meromorphicOrderAt f w - meromorphicOrderAt g w := by
    have le : meromorphicOrderAt g w ≤ meromorphicOrderAt f w := by
      rw [(hf w hw).meromorphicOrderAt_eq, (hg w hw).meromorphicOrderAt_eq]
      exact ENat.monotone_map_iff.2 Nat.mono_cast (le w hw)
    grw [sub_eq_add_neg, ← le]
    simp [← sub_eq_add_neg]
  let h := toMeromorphicNFOn (f / g) U
  have hh : AnalyticOnNhd ℂ h U := fun w hw ↦ by
    rw [← (meromorphicNFOn_toMeromorphicNFOn _ U hw).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn quotient hw,
      meromorphicOrderAt_div (hf w hw).meromorphicAt (hg w hw).meromorphicAt]
    exact order w hw
  refine ⟨h, hh, fun w hw ↦ ?_⟩
  obtain g_zero | ne := (hg w hw).eventually_eq_zero_or_eventually_ne_zero
  · have f_zero : ∀ᶠ z in 𝓝 w, f z = 0 :=
      analyticOrderAt_eq_top.1 (eq_top_mono (le w hw) (analyticOrderAt_eq_top.2 g_zero))
    filter_upwards [f_zero, g_zero] using by simp +contextual
  have punctured : f =ᶠ[𝓝[≠] w] g * h := by
    filter_upwards
      [ne, quotient.toMeromorphicNFOn_eq_self_on_nhdsNE hw] with z ne (eq : h z = f z / g z)
    rw [Pi.mul_apply, eq, mul_div_cancel₀ _ ne]
  exact ((hf w hw).frequently_eq_iff_eventually_eq ((hg w hw).mul (hh w hw))).1 punctured.frequently

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {g : E → ℂ} {U : Set E} {c : E}

theorem analyticAt_limUnder {f : ℂ → F} {c : ℂ} {M : ℝ}
    (hf : ∀ᶠ t in 𝓝[≠] c, AnalyticAt ℂ f t ∧ ‖f t‖ ≤ M) :
    AnalyticAt ℂ (fun t ↦ limUnder (𝓝[≠] t) f) c := by
  let U := {t | t ≠ c → AnalyticAt ℂ f t ∧ ‖f t‖ ≤ M}
  have hU : U ∈ 𝓝 c := eventually_nhdsWithin_iff.1 hf
  have removed : DifferentiableOn ℂ (Function.update f c (limUnder (𝓝[≠] c) f)) U :=
    differentiableOn_update_limUnder_of_bddAbove hU
      (fun t ⟨mem, off⟩ ↦ (mem off).1.differentiableWithinAt)
      ⟨M, forall_mem_image.2 fun t ⟨mem, off⟩ ↦ (mem off).2⟩
  refine (removed.analyticAt hU).congr (eventually_of_mem hU fun t ht ↦ ?_)
  obtain rfl | off := eq_or_ne t c
  · exact Function.update_self ..
  · exact (Function.update_of_ne off ..).trans
      (ht off).1.continuousAt.continuousWithinAt.limUnder_eq.symm

theorem differentiableAt_mul_sq {f : E → ℂ} {b : E → ℝ} (hg : DifferentiableAt ℂ g c)
    (hf : g c ≠ 0 → DifferentiableAt ℂ f c) (hb : ContinuousAt b c)
    (le : ∀ z, g z ≠ 0 → ‖f z‖ ≤ b z) :
    DifferentiableAt ℂ (f * g ^ 2) c := by
  obtain ne | zero := ne_or_eq (g c) 0
  · exact (hf ne).mul (hg.pow 2)
  have small : (f * g ^ 2) =O[𝓝 c] fun z ↦ b z * ‖g z - g c‖ ^ 2 := .of_norm_le fun z ↦ by
    by_cases ne : g z = 0 <;> simp [zero, ne, le]
  have order : VanishesToOrder (f * g ^ 2) c 2 := by
    simpa using! small.trans ((hb.isBigO_one ℝ).mul (hg.isBigO_sub.norm_norm.pow 2))
  exact (order.hasFDerivAt one_lt_two).differentiableAt

variable [FiniteDimensional ℂ E] {b : E → ℝ}

theorem exists_analyticAt_extension_of_norm_le (hg : AnalyticAt ℂ g c) (hne : ¬g =ᶠ[𝓝 c] 0)
    (hb : ContinuousAt b c) (hf : ∀ᶠ z in 𝓝 c, g z ≠ 0 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ b z) :
    ∃ h, AnalyticAt ℂ h c ∧ ∀ᶠ z in 𝓝 c, g z ≠ 0 → h z = f z := by
  obtain ⟨N, on_N, isOpen, mem⟩ := _root_.eventually_nhds_iff.1
    (hg.eventually_analyticAt.and ((hb.eventually_le_const (lt_add_one _)).and hf))
  choose g_analytic b_le f_analytic f_le using on_N
  obtain ⟨v, transverse⟩ := exists_line_not_eventuallyEq_zero hg hne
  have inside : ∀ᶠ y : E × ℂ in 𝓝 (c, 0), y.1 + y.2 • v ∈ N :=
    ContinuousAt.eventually_mem (by fun_prop) (by simpa using isOpen.mem_nhds mem)
  obtain ⟨ρ, hρ, near⟩ : ∃ ρ > 0, ∀ᶠ z in 𝓝 c, (∀ t ∈ closedBall (0 : ℂ) ρ, z + t • v ∈ N) ∧
      ∀ t ∈ sphere (0 : ℂ) ρ, g (z + t • v) ≠ 0 :=
        exists_eventually_forall_sphere_ne_zero (hg.comp_fst_add_snd_smul v) transverse inside
  have on_circle (θ) : AnalyticAt ℂ (fun y : E × ℂ ↦ f (y.1 + y.2 • v)) (c, circleMap 0 ρ θ) := by
    obtain ⟨disc, circle⟩ := near.self_of_nhds
    have mem := circleMap_mem_sphere 0 hρ.le θ
    exact (f_analytic _ (disc _ mem.le) (circle _ mem)).comp_of_eq
      (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) rfl
  refine ⟨fun z ↦ Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 ρ,
    (analyticAt_intervalIntegral (continuous_circleMap 0 ρ) fun θ _ ↦ on_circle θ).const_smul, ?_⟩
  filter_upwards [near] with z ⟨disc, circle⟩ (ne : g z ≠ 0)
  let ℓ (t : ℂ) := z + t • v
  have line (t) : AnalyticAt ℂ ℓ t := by fun_prop
  have centre := mem_closedBall_self (x := (0 : ℂ)) hρ.le
  have on_disc : AnalyticOnNhd ℂ (g ∘ ℓ) (closedBall 0 ρ) :=
    fun t ht ↦ (g_analytic (ℓ t) (disc t ht)).comp (line t)
  have isolated (t) (ht : t ∈ closedBall 0 ρ) : ∀ᶠ s in 𝓝[≠] t, g (ℓ s) ≠ 0 :=
    (on_disc t ht).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (not_eventuallyEq_zero_of_exists_ne_zero isPreconnected_closedBall on_disc
        ⟨0, centre, by simpa [ℓ]⟩ ht)
  let φ (t : ℂ) := limUnder (𝓝[≠] t) (f ∘ ℓ)
  have hφ : AnalyticOnNhd ℂ φ (closedBall 0 ρ) :=
    fun t ht ↦ analyticAt_limUnder (M := b c + 1) <| by
    have in_N : ∀ᶠ s in 𝓝 t, ℓ s ∈ N := (line t).continuousAt (isOpen.mem_nhds (disc t ht))
    filter_upwards [nhdsWithin_le_nhds in_N, isolated t ht] with s hs off
    exact ⟨(f_analytic _ hs off).comp (line s), (f_le _ hs off).trans (b_le _ hs)⟩
  have eq (t) (ht : t ∈ closedBall 0 ρ) (off : g (ℓ t) ≠ 0) : φ t = f (ℓ t) :=
    ((f_analytic (ℓ t) (disc t ht) off).comp (line t)).continuousAt.continuousWithinAt.limUnder_eq
  rw [← abs_of_pos hρ] at hφ eq circle
  calc Real.circleAverage (f ∘ ℓ) 0 ρ = Real.circleAverage φ 0 ρ :=
        Real.circleAverage_congr_sphere fun ζ hζ ↦ (eq ζ hζ.le (circle ζ hζ)).symm
    _ = φ 0 := (hφ.differentiableOn.diffContOnCl_ball subset_rfl).circleAverage
    _ = f z := by simp [eq 0 (by simp) (by simpa [ℓ]), ℓ]

theorem exists_analyticOnNhd_extension_norm_le (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U)
    (hne : ∀ c ∈ U, ¬g =ᶠ[𝓝 c] 0) (hb : ContinuousOn b U)
    (hf : ∀ z ∈ U, g z ≠ 0 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ b z) :
    ∃ h, AnalyticOnNhd ℂ h U ∧ ∀ z ∈ U, ‖h z‖ ≤ b z ∧ (g z ≠ 0 → h z = f z) := by
  let h := extendFrom {z | g z ≠ 0} f
  have near (c) (hc : c ∈ U) : AnalyticAt ℂ h c ∧ (g c ≠ 0 → h c = f c) := by
    have inside := hU.eventually_mem hc
    obtain ⟨H, analytic, H_eq⟩ := exists_analyticAt_extension_of_norm_le (hg c hc) (hne c hc)
      (hb.continuousAt (hU.mem_nhds hc)) (inside.mono hf)
    have agree : H =ᶠ[𝓝 c] h := eventuallyEq_extendFrom
      (inside.mono fun y hy ↦ not_eventually.1 (hne y hy)) analytic.eventually_continuousAt H_eq
    exact ⟨analytic.congr agree, fun ne ↦ agree.eq_of_nhds.symm.trans (H_eq.self_of_nhds ne)⟩
  choose hh eq using near
  refine ⟨h, hh, fun z hz ↦ ⟨?_, eq z hz⟩⟩
  have often : ∃ᶠ y in 𝓝 z, ‖h y‖ ≤ b y := (not_eventually.1 (hne z hz)).mp <|
    (hU.eventually_mem hz).mono fun y hy ne ↦ eq y hy ne ▸ (hf y hy ne).2
  exact le_of_tendsto_of_tendsto_of_frequently (hh z hz).continuousAt.norm
    (hb.continuousAt (hU.mem_nhds hz)) often

theorem isPreconnected_ne_zero (hU : IsOpen U) (hU' : IsPreconnected U)
    (hg : AnalyticOnNhd ℂ g U) : IsPreconnected {z ∈ U | g z ≠ 0} := by
  have hD : IsOpen {z ∈ U | g z ≠ 0} := hg.continuousOn.isOpen_inter_preimage hU isOpen_ne
  refine isPreconnected_of_forall_constant fun φ hφ x hx y hy ↦ ?_
  let χ (z : E) : ℂ := if φ x = φ z then 1 else 0
  have near {z} (hz : z ∈ {z ∈ U | g z ≠ 0}) : χ =ᶠ[𝓝 z] fun _ ↦ χ z := by
    have constant : ∀ᶠ w in 𝓝 z, φ w = φ z :=
      hφ.continuousAt (hD.mem_nhds hz) ((isOpen_discrete {φ z}).mem_nhds rfl)
    exact constant.mono fun w same ↦ by simp [χ, same]
  have bounded (z) : ‖χ z‖ ≤ 1 := by by_cases same : φ x = φ z <;> simp [χ, same]
  have holomorphic : DifferentiableOn ℂ (χ * g ^ 2) U :=
    fun z hz ↦ DifferentiableAt.differentiableWithinAt <|
    differentiableAt_mul_sq (hg z hz).differentiableAt
      (fun ne ↦ (differentiableAt_const _).congr_of_eventuallyEq (near ⟨hz, ne⟩)) continuousAt_const
        fun z _ ↦ bounded z
  have near_x : χ * g ^ 2 =ᶠ[𝓝 x] g ^ 2 :=
    (near hx).mono fun w eq ↦ by simp [eq, show χ x = 1 from if_pos rfl]
  have at_y : χ y * g y ^ 2 = g y ^ 2 := (holomorphic.analyticOnNhd_of_finiteDimensional hU)
    |>.eqOn_of_preconnected_of_eventuallyEq (hg.pow 2) hU' hx.1 near_x hy.1
  simpa [χ] using (mul_eq_right₀ (pow_ne_zero 2 hy.2)).1 at_y

end SeveralVariables
