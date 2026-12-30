import Gln.ForMathlib.Compatibility02.Lemmas

open Complex Filter Metric Set Topology
open scoped Real

namespace Complex

instance instNeBotComapRealImAtTop : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective

end Complex

namespace Function.Periodic

variable {α : Type*} {h A : ℝ} {z q : ℂ}

theorem qParam_add_period (hh : h ≠ 0) (z : ℂ) : qParam h (z + h) = qParam h z := by
  simp [qParam, mul_add, add_div, exp_add, hh]

theorem apply_invQParam_qParam {f : ℂ → α} (hh : h ≠ 0)
    (periodic : ∀ z : ℂ, A < z.im → f (z + h) = f z) (hz : A < z.im) :
    f (invQParam h (qParam h z)) = f z := by
  have horizontal : Periodic (fun t : ℝ => f (z + t)) h := fun t => by
    simpa [add_assoc] using periodic (z + t) (by simpa)
  obtain ⟨k, hk⟩ := qParam_left_inv_mod_period hh z
  simpa [hk] using horizontal.int_mul_eq k

theorem exists_analyticAt_qParam_comp_eq (hh : h ≠ 0) (ne : q ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s q ∧ s q = invQParam h q ∧ ∀ᶠ w in 𝓝 q, qParam h (s w) = w := by
  refine ⟨fun w ↦ h / (2 * π * I) * (log (w / q) + log q), by fun_prop (disch := simp [ne]),
    by simp [invQParam, ne], (eventually_ne_nhds ne).mono fun w hw ↦ ?_⟩
  have h_ne : (h : ℂ) ≠ 0 := mod_cast hh
  calc qParam h _ = exp (log (w / q) + log q) := congrArg exp (by field_simp)
    _ = w := by simp [exp_add, exp_log, hw, ne]

theorem exists_im_pos_qParam_eq (pos : 0 < h) (mem : q ∈ ball 0 1) (ne : q ≠ 0) :
    ∃ u, 0 < u.im ∧ qParam h u = q :=
  ⟨_, im_invQParam_pos_of_norm_lt_one pos (by simpa using mem) ne, qParam_right_inv pos.ne' ne⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}
  (pos : 0 < h) (holomorphic : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
  (periodic : ∀ z : ℂ, 0 < z.im → f (z + h) = f z)
include pos holomorphic periodic

theorem exists_differentiableOn_comp_qParam_eq_of_bounded
    (bounded : (comap im atTop).IsBoundedUnder (· ≤ ·) (‖f ·‖)) :
    ∃ g, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ z, 0 < z.im → g (qParam h z) = f z := by
  have punctured : DifferentiableOn ℂ (f ∘ invQParam h) (ball 0 1 \ {0}) := fun q ⟨mem, ne⟩ => by
    obtain ⟨s, analytic, value, inverse⟩ := exists_analyticAt_qParam_comp_eq pos.ne' ne
    have upper : 0 < (s q).im :=
      value ▸ im_invQParam_pos_of_norm_lt_one pos (mem_ball_zero_iff.1 mem) ne
    have same : f ∘ invQParam h =ᶠ[𝓝 q] f ∘ s := by
      have near := (continuous_im.continuousAt.comp analytic.continuousAt).eventually_const_lt upper
      filter_upwards [inverse, near] with w eq (upper : 0 < (s w).im)
      simpa [eq] using apply_invQParam_qParam pos.ne' periodic upper
    exact (((holomorphic _ upper).comp q analytic.differentiableAt).congr_of_eventuallyEq
      same).differentiableWithinAt
  refine ⟨_, differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds 0 one_pos) punctured
    (IsBoundedUnder.isLittleO_sub_self_inv ?_), fun z hz => ?_⟩
  · obtain ⟨c, le⟩ := bounded
    exact ⟨_, ((invQParam_tendsto pos).eventually le).mono fun _ le => norm_sub_le_of_le le le_rfl⟩
  · simp [qParam_ne_zero, apply_invQParam_qParam pos.ne' periodic hz]

theorem exists_differentiableOn_comp_qParam_eq {a : E}
    (tendsto : Tendsto f (comap im atTop) (𝓝 a)) :
    ∃ g, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = a ∧ ∀ z, 0 < z.im → g (qParam h z) = f z := by
  obtain ⟨g, hg, eq⟩ := exists_differentiableOn_comp_qParam_eq_of_bounded pos holomorphic periodic
    tendsto.norm.isBoundedUnder_le
  have centre : Tendsto (g ∘ qParam h) (comap im atTop) (𝓝 (g 0)) :=
    (hg.analyticAt (ball_mem_nhds 0 one_pos)).continuousAt.continuousWithinAt.tendsto.comp
      (qParam_tendsto pos)
  exact ⟨g, hg, tendsto_nhds_unique_of_eventuallyEq centre tendsto
    ((tendsto_comap.eventually_gt_atTop 0).mono eq), eq⟩

end Function.Periodic

namespace Complex

open Function.Periodic

variable {X : Type*} [TopologicalSpace X] {f y : ℂ → X}

variable (f y) in
structure ExtendsOverPuncture : Prop where
  continuousOn : ContinuousOn f (ball 0 1)
  apply_qParam : ∀ u, 0 < u.im → f (qParam 1 u) = y u

theorem ExtendsOverPuncture.tendsto (h : ExtendsOverPuncture f y) :
    Tendsto y (comap im atTop) (𝓝 (f 0)) :=
  have centre : Tendsto (qParam 1) (comap im atTop) (𝓝 0) :=
    (qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds
  ((h.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto.comp centre).congr'
    ((tendsto_comap.eventually_gt_atTop 0).mono h.apply_qParam)

theorem ExtendsOverPuncture.comp (h : ExtendsOverPuncture f y) {X' : Type*} [TopologicalSpace X']
    {g : X → X'} (hg : Continuous g) : ExtendsOverPuncture (g ∘ f) (g ∘ y) :=
  ⟨hg.comp_continuousOn h.continuousOn, fun u hu ↦ congrArg g (h.apply_qParam u hu)⟩

theorem ExtendsOverPuncture.add_one (h : ExtendsOverPuncture f y) {u : ℂ} (hu : 0 < u.im) :
    y (u + 1) = y u := by
  rw [← h.apply_qParam u hu, ← h.apply_qParam _ (by simpa), ← qParam_add_period one_ne_zero u,
    ofReal_one]

theorem exists_extendsOverPuncture_inv_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F y : ℂ → E} (hF : DifferentiableOn ℂ F (ball 0 1))
    (eq : ∀ u, 0 < u.im → F (qParam 1 u) = y u) (ne : ∀ u, y u ≠ 0) :
    ∃ (ν : ℕ) (G : ℂ → E), G 0 ≠ 0 ∧ ExtendsOverPuncture G fun u ↦ (qParam 1 u ^ ν)⁻¹ • y u := by
  have disc : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  obtain ⟨p, series⟩ := hF.analyticAt disc
  have p_ne : p ≠ 0 := fun zero ↦ by
    have vanishes : ∀ᶠ u in comap im atTop, F (qParam 1 u) = 0 :=
      (qParam_tendsto one_pos).eventually (nhdsWithin_le_nhds (series.locally_zero_iff.2 zero))
    obtain ⟨u, value, hu⟩ := (vanishes.and (tendsto_comap.eventually_gt_atTop 0)).exists
    exact ne u ((eq u hu).symm.trans value)
  have quotient (n) : DifferentiableOn ℂ ((Function.swap dslope 0)^[n] F) (ball 0 1) :=
    Function.Iterate.rec (DifferentiableOn ℂ · (ball 0 1)) hF
      (fun _ ↦ (differentiableOn_dslope disc).2) n
  refine ⟨p.order, _, series.iterate_dslope_fslope_ne_zero p_ne, (quotient _).continuousOn,
    fun u hu ↦ ?_⟩
  rw [← eq u hu, series.eq_pow_order_mul_iterate_dslope, sub_zero,
    inv_smul_smul₀ (pow_ne_zero _ (qParam_ne_zero u))]

end Complex
