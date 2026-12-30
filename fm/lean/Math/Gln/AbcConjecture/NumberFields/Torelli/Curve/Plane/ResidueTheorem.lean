import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.LogDerivative

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_hasResC_ev (h : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ f u) : HasResC f c (planeResidue f c) := by
  obtain ⟨ε, hε, hP⟩ := Plane_ev_nhds h
  have hd : DifferentiableOn ℂ f (closedBall c (ε / 2) \ {c}) := fun u hu => by
    have := mem_closedBall.1 hu.1
    exact (hP u hu.2 (by linarith)).differentiableAt.differentiableWithinAt
  have := Plane_hasResC_disc (by positivity) hd
  rwa [this.planeResidue_eq_of_hasResidue]

theorem Plane_cont_ev (h : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ f u) : ∀ᶠ u in 𝓝[≠] c, ContinuousAt f u :=
  h.mono fun _ hu => hu.continuousAt

theorem Plane_hasResC_deriv (h : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ f u) : HasResC (deriv f) c 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Plane_ev_sphere h] with s hs
  rw [circleIntegral.integral_eq_zero_of_hasDerivWithinAt hs.1.le
    (fun u hu => (hs.2 u hu).differentiableAt.hasDerivAt.hasDerivWithinAt), mul_zero]

theorem eventually_nhdsNE_analyticAt (h : AnalyticAt ℂ f c) : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ f u :=
  nhdsWithin_le_nhds h.eventually_analyticAt

theorem planeResidue_comp_mul_deriv (hf : MeromorphicAt f (g c)) (hg : AnalyticAt ℂ g c) (h0 : deriv g c ≠ 0) :
    planeResidue (fun u => f (g u) * deriv g u) c = planeResidue f (g c) := by
  obtain ⟨r, F, h, hF, hh, e⟩ := Plane_laurent hf
  rw [planeResidue_eq_of_eventuallyEq_laurentForm hF hh e]
  have hne : ∀ᶠ u in 𝓝[≠] c, g u ≠ g c := hg.differentiableAt.hasDerivAt.eventually_ne h0
  have htend : Tendsto g (𝓝[≠] c) (𝓝[≠] (g c)) :=
    tendsto_nhdsWithin_iff.2 ⟨hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hne⟩
  have hgan : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ g u := eventually_nhdsNE_analyticAt hg
  have hFan : AnalyticOnNhd ℂ F {g c}ᶜ := hF.analyticOnNhd isOpen_compl_singleton
  set G1 : ℂ → ℂ := fun u => r * (deriv (fun v => g v - g c) u / (g u - g c)) with hG1d
  set G2 : ℂ → ℂ := deriv (F ∘ g) with hG2d
  set G3 : ℂ → ℂ := fun u => h (g u) * deriv g u with hG3d
  have hG1 : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ G1 u := by
    filter_upwards [hne, hgan] with u hu hga
    have := (analyticAt_const (v := r)).mul (((hga.sub (analyticAt_const (v := g c))).deriv).div
      (hga.sub (analyticAt_const (v := g c))) (sub_ne_zero.2 hu))
    exact this
  have hFg : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ (F ∘ g) u := by
    filter_upwards [hne, hgan] with u hu hga
    exact (hFan (g u) hu).comp hga
  have hG2 : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ G2 u := hFg.mono fun u hu => hu.deriv
  have hG12 : ∀ᶠ u in 𝓝[≠] c, AnalyticAt ℂ (fun u => G1 u + G2 u) u :=
    (hG1.and hG2).mono fun u hu => hu.1.add hu.2
  have hG3 : AnalyticAt ℂ G3 c := (hh.comp hg).mul hg.deriv
  have hord : meromorphicOrderAt (fun v => g v - g c) c = (1 : ℤ) := by
    refine (meromorphicOrderAt_eq_int_iff (hg.sub analyticAt_const).meromorphicAt).2
      ⟨dslope g c, analyticAt_dslope_self hg, by rwa [dslope_same], Eventually.of_forall fun u => ?_⟩
    show g u - g c = _
    rw [zpow_one, smul_eq_mul]
    conv_lhs => rw [Plane_dslope_eq (g := g) (c := c) u]
    ring
  have r1 : planeResidue G1 c = r := by
    have := planeResidue_mul_logDeriv (hg.sub analyticAt_const).meromorphicAt hord (analyticAt_const (v := r))
    rw [Int.cast_one, one_mul] at this
    exact this
  have h1 := Plane_hasResC_ev hG1
  rw [r1] at h1
  have h3 := Plane_hasResC_ev (eventually_nhdsNE_analyticAt hG3)
  rw [planeResidue_eq_zero_of_analyticAt hG3] at h3
  have hs := (h1.add (Plane_hasResC_deriv hFg) (Plane_cont_ev hG1) (Plane_cont_ev hG2)).add h3
    (Plane_cont_ev hG12) (Plane_cont_ev (eventually_nhdsNE_analyticAt hG3))
  rw [add_zero, add_zero] at hs
  refine (hs.congr ?_).planeResidue_eq_of_hasResidue
  filter_upwards [htend.eventually e, hne, hgan] with u hu hu' hga
  have hFd : DifferentiableAt ℂ F (g u) := (hFan (g u) hu').differentiableAt
  simp only [G1, G2, G3, PlaneLaurentForm] at hu ⊢
  rw [hu, deriv_sub_const, deriv_comp u hFd hga.differentiableAt]
  have : g u - g c ≠ 0 := sub_ne_zero.2 hu'
  field_simp


theorem Plane_circle_sum {ι : Type*} (S : Finset ι) (P : ι → ℂ → ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hP : ∀ i ∈ S, ContinuousOn (P i) (sphere c s)) :
    (∮ z in C(c, s), ∑ i ∈ S, P i z) = ∑ i ∈ S, ∮ z in C(c, s), P i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hS : ∀ i ∈ S, ContinuousOn (P i) (sphere c s) := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    rw [circleIntegral.integral_add ((hP a (Finset.mem_insert_self a S)).circleIntegrable hs)
      ((continuousOn_finset_sum S hS).circleIntegrable hs), ih hS]

theorem circleIntegral_eq_sum_planeResidue {s : ℝ} (hs : 0 < s) (T : Finset ℂ) (hT : ↑T ⊆ ball c s)
    (hm : ∀ u ∈ T, MeromorphicAt f u) (h : AnalyticOnNhd ℂ f (closedBall c s \ T)) :
    (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, s), f z = ∑ u ∈ T, planeResidue f u := by
  classical
  have H : ∀ u, ∃ (r : ℂ) (F hh : ℂ → ℂ), u ∈ T →
      DifferentiableOn ℂ F {u}ᶜ ∧ AnalyticAt ℂ hh u ∧ f =ᶠ[𝓝[≠] u] PlaneLaurentForm u r F hh := by
    intro u
    by_cases hu : u ∈ T
    · obtain ⟨r, F, hh, h1, h2, h3⟩ := Plane_laurent (hm u hu)
      exact ⟨r, F, hh, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' hu⟩
  choose r F hh hH using H
  set P : ℂ → ℂ → ℂ := fun u z => r u * (z - u)⁻¹ + deriv (F u) z with hPdef
  have hres : ∀ u ∈ T, planeResidue f u = r u := fun u hu =>
    planeResidue_eq_of_eventuallyEq_laurentForm (hH u hu).1 (hH u hu).2.1 (hH u hu).2.2
  have hPa : ∀ u ∈ T, ∀ z, z ≠ u → AnalyticAt ℂ (P u) z := fun u hu z hz => by
    have := ((analyticAt_const (v := r u)).mul ((analyticAt_id.sub (analyticAt_const (v := u))).inv
      (sub_ne_zero.2 hz))).add (analyticOnNhd_deriv_compl_singleton (hH u hu).1 z hz)
    exact this
  have hSa : ∀ S : Finset ℂ, S ⊆ T → ∀ z, z ∉ S → AnalyticAt ℂ (fun w => ∑ v ∈ S, P v w) z :=
    fun S hS z hz => Finset.analyticAt_fun_sum S fun v hv => hPa v (hS hv) z fun h' => hz (h' ▸ hv)
  set gg : ℂ → ℂ := fun z => f z - ∑ u ∈ T, P u z with hgg
  set A : ℂ → ℂ → ℂ := fun u z => hh u z - ∑ v ∈ T.erase u, P v z with hA
  set gt : ℂ → ℂ := fun z => if z ∈ T then A z z else gg z with hgt
  have hdiff : ∀ z ∈ closedBall c s, DifferentiableAt ℂ gt z := by
    intro z hz
    by_cases hzT : z ∈ T
    · have hev : gt =ᶠ[𝓝 z] A z := by
        have h1 : ∀ᶠ w in 𝓝 z, w ∉ T.erase z :=
          (T.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [h1, eventually_nhdsWithin_iff.1 (hH z hzT).2.2] with w hw1 hw2
        by_cases hwz : w = z
        · subst hwz; simp [gt, hzT]
        · have hwT : w ∉ T := fun hwT => hw1 (Finset.mem_erase.2 ⟨hwz, hwT⟩)
          simp only [gt, hwT, if_false, gg, A]
          rw [hw2 hwz, ← Finset.add_sum_erase T (fun v => P v w) hzT]
          simp only [PlaneLaurentForm, P]
          ring
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((hH z hzT).2.1.sub (hSa (T.erase z) (Finset.erase_subset z T) z (by simp))).differentiableAt
    · have hev : gt =ᶠ[𝓝 z] gg := by
        filter_upwards [T.finite_toSet.isClosed.isOpen_compl.mem_nhds hzT] with w hw
        have hw' : w ∉ T := hw
        simp [gt, hw']
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((h z ⟨hz, hzT⟩).sub (hSa T subset_rfl z hzT)).differentiableAt
  have hsphT : ∀ z ∈ sphere c s, z ∉ T := fun z hz hzT => by
    have := hT hzT; rw [mem_ball] at this; rw [mem_sphere] at hz; linarith
  have h0 : (∮ z in C(c, s), gt z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hs.le countable_empty
      (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => hdiff z (ball_subset_closedBall hz.1))
  have h0' : (∮ z in C(c, s), gg z) = 0 := by
    rw [← h0]
    exact circleIntegral.integral_congr hs.le fun z hz => by simp [gt, hsphT z hz]
  have hsumc : ContinuousOn (fun z => ∑ u ∈ T, P u z) (sphere c s) := fun z hz =>
    (hSa T subset_rfl z (hsphT z hz)).continuousAt.continuousWithinAt
  have hggc : ContinuousOn gg (sphere c s) := fun z hz =>
    ((h z ⟨sphere_subset_closedBall hz, hsphT z hz⟩).continuousAt.sub
      (hSa T subset_rfl z (hsphT z hz)).continuousAt).continuousWithinAt
  have hPc : ∀ u ∈ T, ContinuousOn (P u) (sphere c s) := fun u hu z hz =>
    (hPa u hu z fun h' => hsphT z hz (h' ▸ hu)).continuousAt.continuousWithinAt
  have hf : (fun z => f z) = fun z => gg z + ∑ u ∈ T, P u z := by
    funext z; simp only [gg]; ring
  rw [hf, circleIntegral.integral_add (hggc.circleIntegrable hs.le) (hsumc.circleIntegrable hs.le), h0',
    Plane_circle_sum T P hs.le hPc, zero_add]
  rw [Finset.sum_congr rfl fun u hu => Plane_circle_polar (hT hu) (hH u hu).1,
    Finset.sum_congr rfl fun u hu => hres u hu, ← Finset.mul_sum]
  have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

end AbcNumberFields.Torelli
