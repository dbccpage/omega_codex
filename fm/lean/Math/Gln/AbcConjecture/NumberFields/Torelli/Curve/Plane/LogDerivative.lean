import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.Residues

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_ev_nhds_eq (e : ∀ᶠ u in 𝓝[≠] c, f u = g u) : ∀ᶠ u in 𝓝[≠] c, f =ᶠ[𝓝 u] g := by
  have := (eventually_nhdsWithin_iff.1 e).eventually_nhds
  refine eventually_nhdsWithin_iff.2 (this.mono fun u hu hne => ?_)
  exact (hu.and (isOpen_compl_singleton.eventually_mem hne)).mono fun v hv => hv.1 hv.2

theorem analyticAt_dslope_self (hk : AnalyticAt ℂ g c) : AnalyticAt ℂ (dslope g c) c := by
  obtain ⟨s, hs, hA⟩ := exists_analyticOnNhd_closedBall hk
  have hb : ball c s ∈ 𝓝 c := ball_mem_nhds c hs
  exact ((differentiableOn_dslope hb).2 (hA.differentiableOn.mono ball_subset_closedBall)).analyticAt hb

theorem Plane_dslope_eq (u : ℂ) : g u = g c + (u - c) * dslope g c u := by
  have := sub_smul_dslope g c u; rw [smul_eq_mul] at this; rw [this]; ring

def PlaneLaurentForm (c r : ℂ) (F h : ℂ → ℂ) (u : ℂ) : ℂ := r * (u - c)⁻¹ + deriv F u + h u

theorem Plane_inv_pow_deriv {m : ℕ} (hm : 0 < m) (a : ℂ) {u : ℂ} (hu : u ≠ c) :
    HasDerivAt (fun v => -(a / m) * (v - c) ^ (-(m : ℤ))) (a / (u - c) ^ (m + 1)) u := by
  have h0 : u - c ≠ 0 := sub_ne_zero.2 hu
  have h1 := ((hasDerivAt_zpow (-(m : ℤ)) (u - c) (Or.inl h0)).comp_sub_const u c).const_mul (-(a / m))
  refine h1.congr_deriv ?_
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (-(m : ℤ)) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  push_cast
  field_simp

theorem Plane_laurent_pow (m : ℕ) : ∀ k : ℂ → ℂ, AnalyticAt ℂ k c → ∃ (r : ℂ) (F h : ℂ → ℂ),
    DifferentiableOn ℂ F {c}ᶜ ∧ AnalyticAt ℂ h c ∧ ∀ᶠ u in 𝓝[≠] c, k u / (u - c) ^ m = PlaneLaurentForm c r F h u := by
  induction m with
  | zero =>
    intro k hk
    refine ⟨0, 0, k, differentiableOn_const 0, hk, Eventually.of_forall fun u => ?_⟩
    simp [PlaneLaurentForm]
  | succ m ih =>
    intro k hk
    obtain ⟨r, F, h, hF, hh, e⟩ := ih (dslope k c) (analyticAt_dslope_self hk)
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine ⟨r + k c, F, h, hF, hh, ?_⟩
      filter_upwards [e, self_mem_nhdsWithin] with u hu hne
      have h0 : u - c ≠ 0 := sub_ne_zero.2 hne
      simp only [PlaneLaurentForm, pow_zero, div_one] at hu ⊢
      rw [Plane_dslope_eq (g := k) (c := c) u, hu]
      field_simp
      ring
    · set G : ℂ → ℂ := fun v => -(k c / m) * (v - c) ^ (-(m : ℤ))
      have hG : ∀ u, u ≠ c → HasDerivAt G (k c / (u - c) ^ (m + 1)) u := fun u hu => Plane_inv_pow_deriv hm _ hu
      refine ⟨r, F + G, h, hF.add fun u hu => (hG u hu).differentiableAt.differentiableWithinAt, hh, ?_⟩
      filter_upwards [e, self_mem_nhdsWithin] with u hu hne
      have h0 : u - c ≠ 0 := sub_ne_zero.2 hne
      have hFd : DifferentiableAt ℂ F u := hF.differentiableAt (isOpen_compl_singleton.mem_nhds hne)
      simp only [PlaneLaurentForm] at hu ⊢
      rw [deriv_add hFd (hG u hne).differentiableAt, (hG u hne).deriv]
      rw [Plane_dslope_eq (g := k) (c := c) u]
      have : (k c + (u - c) * dslope k c u) / (u - c) ^ (m + 1) = k c / (u - c) ^ (m + 1) +
          dslope k c u / (u - c) ^ m := by
        field_simp; ring
      rw [this, hu]
      ring

theorem Plane_laurent (hf : MeromorphicAt f c) : ∃ (r : ℂ) (F h : ℂ → ℂ),
    DifferentiableOn ℂ F {c}ᶜ ∧ AnalyticAt ℂ h c ∧ f =ᶠ[𝓝[≠] c] PlaneLaurentForm c r F h := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨r, F, h, hF, hh, e⟩ := Plane_laurent_pow n _ hn
  refine ⟨r, F, h, hF, hh, ?_⟩
  filter_upwards [e, self_mem_nhdsWithin] with u hu hne
  rw [← hu, smul_eq_mul]
  have h0 : (u - c) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.2 hne)
  field_simp

theorem analyticOnNhd_deriv_compl_singleton {a : ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {a}ᶜ) :
    AnalyticOnNhd ℂ (deriv F) {a}ᶜ :=
  (hF.analyticOnNhd isOpen_compl_singleton).deriv

theorem Plane_circle_polar {s : ℝ} {a r : ℂ} {F : ℂ → ℂ} (ha : a ∈ ball c s) (hF : DifferentiableOn ℂ F {a}ᶜ) :
    (∮ z in C(c, s), (r * (z - a)⁻¹ + deriv F z)) = 2 * π * I * r := by
  have hs : 0 < s := pos_of_mem_ball ha
  have hna : ∀ z ∈ sphere c s, z ≠ a := fun z hz h' => by
    rw [h', mem_sphere] at hz; rw [mem_ball] at ha; linarith
  have h1 : CircleIntegrable (fun z => r * (z - a)⁻¹) c s :=
    ContinuousOn.circleIntegrable hs.le fun z hz =>
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 (hna z hz)))).continuousWithinAt
  have h2 : CircleIntegrable (deriv F) c s :=
    ContinuousOn.circleIntegrable hs.le fun z hz => (analyticOnNhd_deriv_compl_singleton hF z (hna z hz)).continuousAt.continuousWithinAt
  rw [circleIntegral.integral_add h1 h2, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball ha,
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hs.le (fun z hz =>
      (hF.differentiableAt (isOpen_compl_singleton.mem_nhds (hna z hz))).hasDerivAt.hasDerivWithinAt)]
  ring

theorem planeResidue_laurentForm {F h : ℂ → ℂ} (hF : DifferentiableOn ℂ F {c}ᶜ) (hh : AnalyticAt ℂ h c) :
    planeResidue (PlaneLaurentForm c r F h) c = r := by
  obtain ⟨s, hs, hA⟩ := exists_analyticOnNhd_closedBall hh
  have hAn : AnalyticOnNhd ℂ (PlaneLaurentForm c r F h) (closedBall c s \ {c}) := fun u hu => by
    have hne : u ≠ c := hu.2
    have := (((analyticAt_const (v := r)).mul ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hne))).add
      (analyticOnNhd_deriv_compl_singleton hF u hne)).add (hA u hu.1)
    exact this
  rw [planeResidue_eq_circleIntegral hs hAn]
  have hsph : ∀ z ∈ sphere c s, z ≠ c := fun z hz h' => by
    rw [h', mem_sphere, dist_self] at hz; exact hs.ne hz
  have h1 : CircleIntegrable (fun z => r * (z - c)⁻¹ + deriv F z) c s :=
    ContinuousOn.circleIntegrable hs.le fun z hz =>
      ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 (hsph z hz)))).add (analyticOnNhd_deriv_compl_singleton hF z (hsph z hz)).continuousAt).continuousWithinAt
  have h2 : CircleIntegrable h c s := ContinuousOn.circleIntegrable hs.le fun z hz =>
    (hA z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  simp only [PlaneLaurentForm]
  rw [circleIntegral.integral_add h1 h2, Plane_circle_polar (mem_ball_self hs) hF,
    circleIntegral_eq_zero_of_differentiable_on_off_countable hs.le countable_empty hA.continuousOn
      (fun u hu => (hA u (ball_subset_closedBall hu.1)).differentiableAt)]
  have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [add_zero]
  field_simp

theorem planeResidue_eq_of_eventuallyEq_laurentForm {F h : ℂ → ℂ} (hF : DifferentiableOn ℂ F {c}ᶜ) (hh : AnalyticAt ℂ h c)
    (e : f =ᶠ[𝓝[≠] c] PlaneLaurentForm c r F h) : planeResidue f c = r := by
  rw [planeResidue_congr e, planeResidue_laurentForm hF hh]

theorem planeResidue_mul_logDeriv (hf : MeromorphicAt f c) {n : ℤ} (h : meromorphicOrderAt f c = n) (hg : AnalyticAt ℂ g c) :
    planeResidue (fun u => g u * (deriv f u / f u)) c = n * g c := by
  obtain ⟨k, hk, hk0, e⟩ := (meromorphicOrderAt_eq_int_iff hf).1 h
  have hkne : ∀ᶠ u in 𝓝[≠] c, k u ≠ 0 := nhdsWithin_le_nhds (hk.continuousAt.eventually_ne hk0)
  have hkan : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ k u := nhdsWithin_le_nhds hk.eventually_analyticAt
  set hh : ℂ → ℂ := fun u => n * dslope g c u + g u * (deriv k u / k u)
  have hhan : AnalyticAt ℂ hh c :=
    (analyticAt_const.mul (analyticAt_dslope_self hg)).add (hg.mul (hk.deriv.div hk hk0))
  refine planeResidue_eq_of_eventuallyEq_laurentForm (F := 0) (differentiableOn_const 0) hhan ?_
  filter_upwards [Plane_ev_nhds_eq e, hkne, hkan, self_mem_nhdsWithin] with u hu hku hka hne
  have h0 : u - c ≠ 0 := sub_ne_zero.2 hne
  have hd : HasDerivAt (fun v => (v - c) ^ n • k v) ((n * (u - c) ^ (n - 1)) * k u + (u - c) ^ n * deriv k u) u := by
    have h1 := ((hasDerivAt_zpow n (u - c) (Or.inl h0)).comp_sub_const u c)
    have := h1.mul hka.differentiableAt.hasDerivAt
    simp only [smul_eq_mul]
    convert this using 1
  have hd0 : deriv (0 : ℂ → ℂ) u = 0 := deriv_const u 0
  rw [hu.deriv_eq, hd.deriv, hu.eq_of_nhds]
  simp only [PlaneLaurentForm, smul_eq_mul, hd0, add_zero, hh]
  rw [Plane_dslope_eq (g := g) (c := c) u, zpow_sub_one₀ h0]
  have hz : (u - c) ^ n ≠ 0 := zpow_ne_zero n h0
  field_simp
  ring

end AbcNumberFields.Torelli
