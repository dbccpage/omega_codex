import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Extremal
open Filter Topology Metric Complex Asymptotics
open scoped Real

section partialDerivatives
variable {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ}

def derivFst (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := deriv (fun s => f (s, x.2)) x.1

def derivSnd (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := deriv (fun u => f (x.1, u)) x.2

theorem hasDerivAt_fst (h : AnalyticAt ℂ f x) : HasDerivAt (fun s => f (s, x.2)) (derivFst f x) x.1 :=
  h.curry_left.differentiableAt.hasDerivAt

theorem hasDerivAt_snd (h : AnalyticAt ℂ f x) : HasDerivAt (fun u => f (x.1, u)) (derivSnd f x) x.2 :=
  h.curry_right.differentiableAt.hasDerivAt

theorem derivFst_eq (h : AnalyticAt ℂ f x) : derivFst f x = fderiv ℂ f x (1, 0) :=
  (h.differentiableAt.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv

theorem derivSnd_eq (h : AnalyticAt ℂ f x) : derivSnd f x = fderiv ℂ f x (0, 1) :=
  (h.differentiableAt.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv

theorem analyticAt_derivFst (h : AnalyticAt ℂ f x) : AnalyticAt ℂ (derivFst f) x :=
  (((ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).analyticAt _).comp h.fderiv).congr
    (h.eventually_analyticAt.mono fun _ hy => (derivFst_eq hy).symm)

theorem analyticAt_derivSnd (h : AnalyticAt ℂ f x) : AnalyticAt ℂ (derivSnd f) x :=
  (((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp h.fderiv).congr
    (h.eventually_analyticAt.mono fun _ hy => (derivSnd_eq hy).symm)

end partialDerivatives

theorem exists_eq_pow_mul {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {z : ℂ} (hz : z ∈ U)
    (h : ¬∀ᶠ u in 𝓝 z, f u = 0) :
    ∃ (n : ℕ) (k : ℂ → ℂ), AnalyticOnNhd ℂ k U ∧ k z ≠ 0 ∧ f = fun u => (u - z) ^ n * k u := by
  obtain ⟨n, k, hk, hk0, e⟩ := (hf z hz).exists_eventuallyEq_pow_smul_nonzero_iff.2 h
  refine ⟨n, fun u => if u = z then k z else f u / (u - z) ^ n, fun u hu => ?_, by simpa, ?_⟩
  · by_cases huz : u = z
    · subst huz
      refine hk.congr (e.mono fun v hv => ?_)
      by_cases hvu : v = u
      · simp [hvu]
      · simp [hvu, hv, sub_eq_zero]
    · refine ((hf u hu).fun_div (g := fun v => (v - z) ^ n) (by fun_prop)
        (pow_ne_zero _ (sub_ne_zero.2 huz))).congr ?_
      filter_upwards [eventually_ne_nhds huz] with v hv
      simp [hv]
  · funext u
    dsimp only
    split_ifs with huz
    · exact huz ▸ e.self_of_nhds
    · rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 huz))]

theorem exists_circleIntegral_eq_sum {f G : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hG : AnalyticOnNhd ℂ G (closedBall c R)) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (h0 : ∀ u ∈ sphere c R, f u ≠ 0) :
    ∃ m : Multiset ℂ, (∀ z, z ∈ m ↔ z ∈ closedBall c R ∧ f z = 0) ∧
      (∮ u in C(c, R), G u * (deriv f u / f u)) = 2 * π * I * (m.map G).sum := by
  obtain ⟨w, hw⟩ : (sphere c R).Nonempty := NormedSpace.sphere_nonempty.2 hR.le
  have hconn := (convex_closedBall c R).isPreconnected
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℂ, ∀ z ∈ closedBall c R, f z = 0 → z ∈ Z := by
    have := (isCompact_closedBall c R).finite_sdiff_of_mem_codiscreteWithin
      ((hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hconn).resolve_left
        fun h => h0 w hw (h (sphere_subset_closedBall hw)))
    exact ⟨this.toFinset, fun z hz h => this.mem_toFinset.2 ⟨hz, not_not.2 h⟩⟩
  induction Z using Finset.induction_on generalizing f with
  | empty =>
    have hne : ∀ z ∈ closedBall c R, f z ≠ 0 := fun z hz h => by simpa using hZ z hz h
    refine ⟨0, fun z => by simpa using hne z, ?_⟩
    simpa using ((hG.mul (hf.deriv.div hf hne)).differentiableOn.diffContOnCl_ball
      subset_rfl).circleIntegral_eq_zero hR.le
  | insert z Z _ ih =>
    by_cases hz : z ∈ closedBall c R ∧ f z = 0
    swap
    · exact ih hf h0 fun u hu h => (Finset.mem_insert.1 (hZ u hu h)).resolve_left
        fun e => hz (e ▸ ⟨hu, h⟩)
    have hzb : z ∈ ball c R := lt_of_le_of_ne (α := ℝ) hz.1 fun h => h0 z h hz.2
    have hne : ∀ u ∈ sphere c R, u - z ≠ 0 := fun u hu h => h0 u hu (sub_eq_zero.1 h ▸ hz.2)
    obtain ⟨n, k, hk, hkz, rfl⟩ := exists_eq_pow_mul hf hz.1 fun h => h0 w hw
      (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz.1 h (sphere_subset_closedBall hw))
    obtain _ | n := n
    · exact (hkz (by simpa using hz.2)).elim
    have hk0 : ∀ u ∈ sphere c R, k u ≠ 0 := fun u hu => right_ne_zero_of_mul (h0 u hu)
    obtain ⟨m, hm, e⟩ := ih hk hk0 fun u hu h =>
      (Finset.mem_insert.1 (hZ u hu (by simp [h]))).resolve_left fun e => hkz (e ▸ h)
    refine ⟨Multiset.replicate (n + 1) z + m, fun u => ?_, ?_⟩
    · simp only [Multiset.mem_add, Multiset.mem_replicate, hm, mul_eq_zero, pow_eq_zero_iff', sub_eq_zero]
      grind
    have hG' := hG.continuousOn.mono sphere_subset_closedBall
    have hk' := hk.mono sphere_subset_closedBall
    rw [circleIntegral.integral_congr hR.le
      (g := fun u => (n + 1 : ℂ) * ((u - z)⁻¹ • G u) + G u * (deriv k u / k u)),
      circleIntegral.integral_add, circleIntegral.integral_const_mul, e,
      hG.differentiableOn.circleIntegral_sub_inv_smul hzb]
    · simp
      ring
    · exact (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).inv₀ hne).smul
        hG')).circleIntegrable hR.le
    · exact (hG'.mul (hk'.deriv.div hk' hk0).continuousOn).circleIntegrable hR.le
    · intro u hu
      have h1 := hne u hu
      have h2 := hk0 u hu
      simp only [((((hasDerivAt_id' u).sub_const z).fun_pow (n + 1)).fun_mul
        (hk' u hu).differentiableAt.hasDerivAt).deriv, Nat.add_sub_cancel, smul_eq_mul]
      push_cast
      field_simp
      ring

theorem differentiableAt_circleIntegral {F : ℂ × ℂ → ℂ} {s c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ u ∈ sphere c R, AnalyticAt ℂ F (s, u)) :
    DifferentiableAt ℂ (fun s => ∮ u in C(c, R), F (s, u)) s := by
  have hmem := circleMap_mem_sphere c hR
  have hcont (F : ℂ × ℂ → ℂ) (t : ℂ) (h : ∀ u ∈ sphere c R, AnalyticAt ℂ F (t, u)) :
      Continuous fun θ => deriv (circleMap c R) θ • F (t, circleMap c R θ) := by
    simp only [deriv_circleMap, smul_eq_mul]
    exact Continuous.fun_mul (by fun_prop) (continuous_iff_continuousAt.2 fun θ =>
      (h _ (hmem θ)).continuousAt.comp (f := fun θ => (t, circleMap c R θ)) (by fun_prop))
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
    (f := fun u => derivFst F (s, u))
    fun u hu => (analyticAt_derivFst (hF u hu)).curry_right.continuousAt.continuousWithinAt
  have h : ∀ᶠ t in 𝓝 s, ∀ u ∈ sphere c R, AnalyticAt ℂ F (t, u) ∧ ‖derivFst F (t, u)‖ < M + 1 :=
    (isCompact_sphere c R).eventually_forall_of_forall_eventually fun u hu =>
      (hF u hu).eventually_analyticAt.and ((analyticAt_derivFst (hF u hu)).continuousAt.norm.eventually
        (gt_mem_nhds ((hM u hu).trans_lt (lt_add_one M))))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t θ => deriv (circleMap c R) θ • F (t, circleMap c R θ))
    (F' := fun t θ => deriv (circleMap c R) θ • derivFst F (t, circleMap c R θ))
    (bound := fun _ => |R| * (M + 1)) h
    (h.mono fun t ht => (hcont F t fun u hu => (ht u hu).1).aestronglyMeasurable)
    ((hcont F s hF).intervalIntegrable _ _)
    (hcont _ s fun u hu => analyticAt_derivFst (hF u hu)).aestronglyMeasurable
    (.of_forall fun θ _ t ht => ?_) intervalIntegrable_const
    (.of_forall fun θ _ t ht => (hasDerivAt_fst (ht _ (hmem θ)).1).const_mul _)).2.differentiableAt
  simpa using mul_le_mul_of_nonneg_left (ht _ (hmem θ)).2.le (abs_nonneg R)

theorem frequently_zero_and_lt_re {f G : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hf : AnalyticAt ℂ f x)
    (hG : AnalyticAt ℂ G x) (hx : f x = 0) (hiso : ∀ᶠ u in 𝓝[≠] x.2, f (x.1, u) ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ y in 𝓝 x, f y = 0 ∧ (G x).re - ε * ‖y.1 - x.1‖ ^ 2 < (G y).re := by
  intro hcon
  obtain ⟨s₀, u₀⟩ := x
  obtain ⟨η, hη, h⟩ := nhds_basis_closedBall.eventually_iff.1 ((eventually_nhdsWithin_iff.1 hiso).and
    (((Continuous.prodMk_right s₀).tendsto u₀).eventually
      (hf.eventually_analyticAt.and (hG.eventually_analyticAt.and hcon)).eventually_nhds))
  have h1 : ∀ᶠ s in 𝓝 s₀, ∀ u ∈ closedBall u₀ η, AnalyticAt ℂ f (s, u) ∧ AnalyticAt ℂ G (s, u) ∧
      ¬(f (s, u) = 0 ∧ (G (s₀, u₀)).re - ε * ‖s - s₀‖ ^ 2 < (G (s, u)).re) :=
    (isCompact_closedBall u₀ η).eventually_forall_of_forall_eventually fun u hu => (h hu).2
  have h2 : ∀ᶠ s in 𝓝 s₀, ∀ u ∈ sphere u₀ η, f (s, u) ≠ 0 :=
    (isCompact_sphere u₀ η).eventually_forall_of_forall_eventually fun u hu =>
      (h1.self_of_nhds u (sphere_subset_closedBall hu)).1.continuousAt.eventually_ne
        ((h (sphere_subset_closedBall hu)).1 (ne_of_mem_sphere hu hη.ne'))
  obtain ⟨δ, hδ, h3⟩ := nhds_basis_closedBall.eventually_iff.1 (h1.and h2)
  let G₁ : ℂ × ℂ → ℂ := fun y => G y - ((G (s₀, u₀)).re - ε * δ ^ 2 : ℝ)
  have hG₁ {s u} (hs : s ∈ closedBall s₀ δ) (hu : u ∈ closedBall u₀ η) : AnalyticAt ℂ G₁ (s, u) :=
    ((h3 hs).1 u hu).2.1.sub analyticAt_const
  let S : ℂ → ℂ := fun s => (∮ u in C(u₀, η), G₁ (s, u) * (derivSnd f (s, u) / f (s, u))) / (2 * π * I)
  have hS : DifferentiableOn ℂ S (closedBall s₀ δ) := fun s hs =>
    ((differentiableAt_circleIntegral (F := fun y => G₁ y * (derivSnd f y / f y)) hη.le fun u hu =>
      have hu' := sphere_subset_closedBall hu
      (hG₁ hs hu').mul ((analyticAt_derivSnd ((h3 hs).1 u hu').1).div ((h3 hs).1 u hu').1
        ((h3 hs).2 u hu))).div_const _).differentiableWithinAt
  have hsum {s} (hs : s ∈ closedBall s₀ δ) : ∃ m : Multiset ℂ,
      (∀ u, u ∈ m ↔ u ∈ closedBall u₀ η ∧ f (s, u) = 0) ∧
        (S s).re = (m.map fun u => (G (s, u)).re - ((G (s₀, u₀)).re - ε * δ ^ 2)).sum := by
    obtain ⟨m, hm, e⟩ := exists_circleIntegral_eq_sum (f := fun u => f (s, u)) (G := fun u => G₁ (s, u))
      hη (fun u hu => (hG₁ hs hu).curry_right) (fun u hu => ((h3 hs).1 u hu).1.curry_right) (h3 hs).2
    refine ⟨m, hm, ?_⟩
    rw [show S s = _ from div_eq_of_eq_mul two_pi_I_ne_zero (e.trans (mul_comm _ _))]
    exact (map_multiset_sum reAddGroupHom _).trans (congrArg _ (Multiset.map_map _ _ _))
  have hmax : ‖exp (S s₀)‖ ≤ 1 := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hS.cexp.diffContOnCl_ball subset_rfl)
      (fun s hs => ?_) (subset_closure (mem_ball_self hδ))
    rw [frontier_ball _ hδ.ne'] at hs
    obtain ⟨m, hm, e⟩ := hsum (sphere_subset_closedBall hs)
    rw [norm_exp, Real.exp_le_one_iff, e]
    refine (Multiset.sum_map_le_sum_map _ (fun _ => 0) fun u hu => ?_).trans (by simp)
    have := ((h3 (sphere_subset_closedBall hs)).1 u ((hm u).1 hu).1).2.2
    rw [mem_sphere_iff_norm.1 hs, not_and, not_lt] at this
    exact sub_nonpos.2 (this ((hm u).1 hu).2)
  obtain ⟨m, hm, e⟩ := hsum (mem_closedBall_self hδ.le)
  rw [norm_exp, Real.exp_le_one_iff, e] at hmax
  refine hmax.not_gt (lt_of_eq_of_lt (by simp) (Multiset.sum_lt_sum_of_nonempty (f := fun _ => 0)
    (fun h0 => ?_) fun u hu => ?_))
  · simpa [h0] using (hm u₀).2 ⟨mem_closedBall_self hη.le, hx⟩
  · obtain rfl : u = u₀ := by_contra fun hne => (h ((hm u).1 hu).1).1 hne ((hm u).1 hu).2
    rw [sub_sub_cancel]
    positivity

theorem frequently_zero_and_fst_ne {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hf : AnalyticAt ℂ f x) (hx : f x = 0)
    (hiso : ∀ᶠ u in 𝓝[≠] x.2, f (x.1, u) ≠ 0) : ∃ᶠ y in 𝓝 x, f y = 0 ∧ y.1 ≠ x.1 :=
  (frequently_zero_and_lt_re hf (analyticAt_const (v := 0)) hx hiso one_pos).mono fun y hy =>
    ⟨hy.1, fun h => by simpa [h] using hy.2⟩

theorem sub_isLittleO_deriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    (fun u => f u - f z) =o[𝓝 z] deriv f := by
  by_cases h : ∀ᶠ u in 𝓝 z, f u - f z = 0
  · exact EventuallyEq.trans_isLittleO h (isLittleO_zero _ _)
  obtain ⟨n, k, hk, hk0, e⟩ := (hf.fun_sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.2 h
  obtain _ | n := n
  · exact (hk0 (by simpa using e.self_of_nhds.symm)).elim
  have h1 := hk.continuousAt
  have h2 := hk.deriv.continuousAt
  have hc : ContinuousAt (fun u => (n + 1) * k u + (u - z) * deriv k u) z := by fun_prop
  have h0 : (n + 1) * k z + (z - z) * deriv k z ≠ 0 := by simp [hk0, Nat.cast_add_one_ne_zero]
  refine isLittleO_iff_exists_eq_mul.2
    ⟨fun u => (u - z) * k u / ((n + 1) * k u + (u - z) * deriv k u), ?_, ?_⟩
  · have : ContinuousAt (fun u => (u - z) * k u / ((n + 1) * k u + (u - z) * deriv k u)) z :=
      .div (by fun_prop) hc h0
    simpa using this.tendsto
  filter_upwards [e.eventually_nhds, hk.eventually_analyticAt, hc.eventually_ne h0] with u hu hku hne
  have := (((((hasDerivAt_id' u).sub_const z).fun_pow (n + 1)).fun_mul
    hku.differentiableAt.hasDerivAt).congr_of_eventuallyEq hu).deriv
  rw [deriv_sub_const] at this
  rw [hu.self_of_nhds, Pi.mul_apply, this, div_mul_eq_mul_div, eq_div_iff hne]
  simp only [Nat.add_sub_cancel, smul_eq_mul]
  push_cast
  ring

theorem isLittleO_derivFst {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hf : AnalyticAt ℂ f x) :
    (fun y => f y - f (x.1, y.2) - derivFst f x * (y.1 - x.1)) =o[𝓝 x] fun y => y.1 - x.1 := by
  have := hf.hasStrictFDerivAt.isLittleO.comp_tendsto
    ((by fun_prop : Continuous fun y : ℂ × ℂ => (y, (x.1, y.2))).tendsto x)
  have e (y : ℂ × ℂ) : y - (x.1, y.2) = (y.1 - x.1) • ((1, 0) : ℂ × ℂ) := by ext <;> simp
  simp only [Function.comp_def, e, map_smul, ← derivFst_eq hf, smul_eq_mul,
    mul_comm _ (derivFst f x)] at this
  exact this.trans_isBigO (isBigO_of_le _ fun y => by simp)

theorem isLittleO_criticalValue {r : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hr : AnalyticAt ℂ r x) :
    (fun y => r y - r x - derivFst r x * (y.1 - x.1)) =o[𝓝[{y | derivSnd r y = 0}] x]
      fun y => y.1 - x.1 := by
  have h1 : (fun y => derivSnd r (x.1, y.2)) =O[𝓝[{y | derivSnd r y = 0}] x] fun y => y.1 - x.1 := by
    refine (((isLittleO_derivFst (analyticAt_derivSnd hr)).isBigO.add
      (isBigO_const_mul_self (derivFst (derivSnd r) x) _ _)).neg_left.mono nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun y (hy : _ = _) => ?_) .rfl
    simp [hy]
  have h2 := ((sub_isLittleO_deriv hr.curry_right).comp_tendsto
    (continuousAt_snd.mono_left nhdsWithin_le_nhds)).trans_isBigO h1
  refine (((isLittleO_derivFst hr).mono nhdsWithin_le_nhds).add h2).congr_left fun y => ?_
  simp only [Function.comp_def]
  ring

end MainClauses.AnabelianReciprocity.Forms.Hecke.Extremal
