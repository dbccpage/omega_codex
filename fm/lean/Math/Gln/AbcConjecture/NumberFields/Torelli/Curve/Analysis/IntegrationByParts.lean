import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
namespace SurfaceResidueTheorem
open Complex MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate Real

private lemma eventually_dzBar_eq {f m u : ℂ → ℂ} {c : ℂ} (hm : MeromorphicAt m c)
    (hu : ContDiffAt ℝ 1 u c) (he : f =ᶠ[𝓝[≠] c] m + u) :
    ∀ᶠ z in 𝓝[≠] c, dzBar f =ᶠ[𝓝 z] dzBar u := by
  have hS : {w | f w = m w + u w ∧ AnalyticAt ℂ m w ∧ ContDiffAt ℝ 1 u w} ∈ 𝓝[≠] c :=
    he.and (hm.eventually_analyticAt.and (nhdsWithin_le_nhds (hu.eventually (by simp))))
  obtain ⟨U, hUo, hcU, hUS⟩ := mem_nhdsWithin.1 hS
  have hO : IsOpen (U ∩ {c}ᶜ) := hUo.inter isOpen_compl_singleton
  filter_upwards [inter_mem_nhdsWithin {c}ᶜ (hUo.mem_nhds hcU)] with z hz
  filter_upwards [hO.mem_nhds ⟨hz.2, hz.1⟩] with w hw
  obtain ⟨-, hmw, huw⟩ := hUS hw
  have hfw : f =ᶠ[𝓝 w] fun v => m v + u v := by
    filter_upwards [hO.mem_nhds hw] with v hv
    exact (hUS hv).1
  rw [dzBar_congr hfw, dzBar_add (hmw.differentiableAt.restrictScalars ℝ)
    (huw.differentiableAt one_ne_zero), dzBar_eq_zero_of_holomorphic hmw.differentiableAt, zero_add]

private lemma bound_of_eventually_dzBar {F v : ℂ → ℂ} {c : ℂ} (hv : ContDiffAt ℝ 1 v c)
    (he : ∀ᶠ z in 𝓝[≠] c, F =ᶠ[𝓝 z] dzBar v) :
    ∃ A, ∀ᶠ z in 𝓝[≠] c, ContinuousAt F z ∧ ‖F z‖ ≤ A / ‖z - c‖ := by
  have hc : ContinuousAt (dzBar v) c := (contDiffAt_dzBar (n := 0) (by simpa using hv)).continuousAt
  refine ⟨‖dzBar v c‖ + 1, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 c, ‖dzBar v z‖ < ‖dzBar v c‖ + 1 :=
    hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  have h3 : ∀ᶠ z in 𝓝 c, ‖z - c‖ < 1 := by
    filter_upwards [ball_mem_nhds c one_pos] with z hz
    simpa [dist_eq_norm] using hz
  filter_upwards [he, nhdsWithin_le_nhds (h1.and ((hv.eventually (by simp)).and h3)),
    self_mem_nhdsWithin] with z hz hb hzc
  obtain ⟨hb, hd, hn⟩ := hb
  refine ⟨(contDiffAt_dzBar (n := 0) (by simpa using hd)).continuousAt.congr hz.symm, ?_⟩
  have hpos : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
  rw [hz.eq_of_nhds]
  exact hb.le.trans (le_div_self (by positivity) hpos hn.le)

private lemma hasResC_of_eq_add {f m u : ℂ → ℂ} {c : ℂ} (hm : MeromorphicAt m c)
    (hu : ContDiffAt ℝ 1 u c) (he : f =ᶠ[𝓝[≠] c] m + u) : HasResC f c (planeResidue m c) := by
  have hcu : ∀ᶠ z in 𝓝[≠] c, ContinuousAt u z :=
    nhdsWithin_le_nhds ((hu.eventually (by simp)).mono fun z h => h.continuousAt)
  have hu0 : HasResC u c 0 := by
    refine hasResC_of_tendsto hcu ?_
    have : Tendsto (fun z => (z - c) * u z) (𝓝 c) (𝓝 ((c - c) * u c)) :=
      ((continuous_sub_right c).continuousAt.mul hu.continuousAt)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hsum := (hasResC_of_meromorphicAt hm).add hu0
    (hm.eventually_analyticAt.mono fun z h => h.continuousAt) hcu
  simpa using hsum.congr he.symm

variable [UptoStokes]

private lemma int_delBar_eq_zero {S : Surf} {a : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 1 1 0 a P) :
    S.int (S.delBar₂ 1 a) = 0 := by
  simpa using Surf.stokes ∅ (fun P _ => hc P) (Surf.areaIntegrable_of_surfaceContDiffAt fun P => (hc P).delBar_surfaceContDiffAt)
    (fun _ => 0) (by simp)

private lemma int_del_eq_zero {S : Surf} {a : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 1 0 1 a P) :
    S.int (S.del 1 a) = 0 := by
  have e : S.del 1 a = fun P => conj (S.delBar₂ 1 (fun Q => conj (a Q)) P) := by
    funext P
    rw [Surf.delBar_conj, conj_conj]
  rw [e, Surf.int_conj, int_delBar_eq_zero fun P => (hc P).conj, map_zero]

private lemma integral_mul_delBar_eq_neg {S : Surf} {a b : S.C → ℂ} {p : ℤ} (ha : ∀ P, S.SurfaceContDiffAt 1 p 0 a P)
    (hb : ∀ P, S.SurfaceContDiffAt 1 (1 - p) 0 b P) :
    S.int (fun P => a P * S.delBar₂ (1 - p) b P) = -S.int fun P => S.delBar₂ p a P * b P := by
  have hp : p + (1 - p) = 1 := by ring
  have hab : ∀ P, S.SurfaceContDiffAt 1 1 0 (fun Q => a Q * b Q) P := fun P => by
    simpa [hp] using (ha P).mul (hb P)
  have e : S.delBar₂ 1 (fun Q => a Q * b Q) =
      fun P => S.delBar₂ p a P * b P + a P * S.delBar₂ (1 - p) b P := by
    funext P
    rw [← Surf.delBar_mul₂ (ha P) (hb P), hp]
  have h1 : S.AreaIntegrable fun P => S.delBar₂ p a P * b P := Surf.areaIntegrable_of_surfaceContDiffAt fun P => by
    simpa [hp] using ((ha P).delBar_surfaceContDiffAt (n := 0)).mul ((hb P).of_le zero_le_one)
  have h2 : S.AreaIntegrable fun P => a P * S.delBar₂ (1 - p) b P := Surf.areaIntegrable_of_surfaceContDiffAt fun P => by
    simpa [hp] using ((ha P).of_le zero_le_one).mul ((hb P).delBar_surfaceContDiffAt (n := 0))
  have h := int_delBar_eq_zero hab
  rw [e, Surf.int_add h1 h2] at h
  linear_combination h

private lemma int_mul_del_eq {S : Surf} {a b : S.C → ℂ} {q : ℤ} (ha : ∀ P, S.SurfaceContDiffAt 1 0 q a P)
    (hb : ∀ P, S.SurfaceContDiffAt 1 0 (1 - q) b P) :
    S.int (fun P => a P * S.del (1 - q) b P) = -S.int fun P => S.del q a P * b P := by
  have hq : q + (1 - q) = 1 := by ring
  have hab : ∀ P, S.SurfaceContDiffAt 1 0 1 (fun Q => a Q * b Q) P := fun P => by
    simpa [hq] using (ha P).mul (hb P)
  have e : S.del 1 (fun Q => a Q * b Q) =
      fun P => S.del q a P * b P + a P * S.del (1 - q) b P := by
    funext P
    rw [← Surf.del_mul (ha P) (hb P), hq]
  have h1 : S.AreaIntegrable fun P => S.del q a P * b P := Surf.areaIntegrable_of_surfaceContDiffAt fun P => by
    simpa [hq] using ((ha P).del (n := 0)).mul ((hb P).of_le zero_le_one)
  have h2 : S.AreaIntegrable fun P => a P * S.del (1 - q) b P := Surf.areaIntegrable_of_surfaceContDiffAt fun P => by
    simpa [hq] using ((ha P).of_le zero_le_one).mul ((hb P).del (n := 0))
  have h := int_del_eq_zero hab
  rw [e, Surf.int_add h1 h2] at h
  linear_combination h

private lemma stokes_of_poles {S : Surf} {a : S.C → ℂ} (T : Finset S.C)
    (hc : ∀ P ∉ T, S.SurfaceContDiffAt 1 1 0 a P) (m : S.C → ℂ → ℂ) (hm : ∀ P ∈ T, S.PoleAt 1 a P (m P)) :
    S.AreaIntegrable (S.delBar₂ 1 a) ∧ S.int (S.delBar₂ 1 a) = -π * ∑ P ∈ T, planeResidue (m P) (S.pt P) := by
  have hi : S.AreaIntegrable (S.delBar₂ 1 a) := by
    refine Surf.intble_of_pole fun P => ?_
    have hF := (Surf.chartCoeff_delBar (S := S) (P := P) (a := a) (p := 1)).eventuallyEq_nhds
    by_cases hP : P ∈ T
    · obtain ⟨hmer, u, hu, he⟩ := hm P hP
      refine bound_of_eventually_dzBar hu ?_
      filter_upwards [eventually_dzBar_eq hmer hu he, nhdsWithin_le_nhds hF] with z h1 h2
      exact h2.trans h1
    · exact bound_of_eventually_dzBar (hc P hP) (nhdsWithin_le_nhds hF)
  refine ⟨hi, Surf.stokes T hc hi (fun P => planeResidue (m P) (S.pt P)) fun P hP => ?_⟩
  obtain ⟨hmer, u, hu, he⟩ := hm P hP
  exact hasResC_of_eq_add hmer hu he

private lemma sum_res_eq_zero {S : Surf} {a : S.C → ℂ} (ha : S.IsMeromorphicTensor 1 a) (T : Finset S.C)
    (hT : ∀ P ∉ T, 0 ≤ S.ord 1 a P) : ∑ P ∈ T, S.res a P = 0 := by
  classical
  have hB : {P | ¬ S.HolAt 1 a P}.Finite := Filter.eventually_cofinite.1 ha.eventually_holAt
  have hc : ∀ P ∉ T ∪ hB.toFinset, S.SurfaceContDiffAt 1 1 0 a P := fun P hP => by
    have h : S.HolAt 1 a P := by
      by_contra h
      exact hP (Finset.mem_union_right _ (hB.mem_toFinset.2 h))
    exact h.smoothAt.surfaceContDiffAt_of_smoothAt 1
  have h := (stokes_of_poles (T ∪ hB.toFinset) hc (fun P => S.rd 1 0 a P) fun P _ =>
    ⟨ha P, 0, contDiffAt_const, Eventually.of_forall fun z => by simp⟩).2
  have h0 : S.int (S.delBar₂ 1 a) = 0 := by
    rw [Surf.int_congr (k := fun _ => 0) ?_, Surf.int_zero]
    filter_upwards [ha.eventually_holAt] with P hP
    exact hP.delBar_eq_zero_of_holAt
  have hs : ∑ P ∈ T ∪ hB.toFinset, S.res a P = 0 := by
    rw [h0] at h
    simpa [Surf.res, Real.pi_ne_zero] using h.symm
  rw [Finset.sum_subset (f := fun P => S.res a P) Finset.subset_union_left fun P _ hP =>
    planeResidue_eq_zero_of_order_nonneg (ha P) (hT P hP)]
  exact hs

private lemma degree_eq_zero {S : Surf} {a : S.C → ℂ} {D : S.C →₀ ℤ} (ha : S.IsDiv 0 a D) :
    D.degree = 0 := by
  classical
  set b : S.C → ℂ := fun Q => (a Q)⁻¹ * S.del 0 a Q with hb
  have hmer : S.IsMeromorphicTensor 1 b := fun P => by
    have h0 : S.IsMeromorphicTensorAt 0 (fun Q => (a Q)⁻¹) P := by simpa using (ha.1 P).inv
    exact h0.fun_mul (ha.1 P).del
  have hres : ∀ P, S.res b P = D P := fun P => by
    have e : S.rd 1 0 b P =ᶠ[𝓝[≠] S.pt P]
        fun z => 1 * (deriv (S.rd 0 0 a P) z / S.rd 0 0 a P z) := by
      filter_upwards [(ha.1 P).chartCoeff_del_eventuallyEq_deriv] with z hz
      have h1 : S.rd 1 0 b P z = (a (S.loc P z))⁻¹ * S.rd 1 0 (S.del 0 a) P z :=
        Surf.pull_fun_mul
      rw [h1, hz]
      simp only [Surf.chartCoeff_type_zero_zero]
      ring
    have h := planeResidue_mul_logDeriv (ha.1 P) (ha.2 P) (analyticAt_const (v := (1 : ℂ)))
    rw [Surf.res, planeResidue_congr e, h, mul_one]
  have hB : {P | ¬ S.HolAt 1 b P}.Finite := Filter.eventually_cofinite.1 hmer.eventually_holAt
  have hT : ∀ P ∉ D.support ∪ hB.toFinset, 0 ≤ S.ord 1 b P := fun P hP => by
    have h : S.HolAt 1 b P := by
      by_contra h
      exact hP (Finset.mem_union_right _ (hB.mem_toFinset.2 h))
    exact h.ord_nonneg
  have h := sum_res_eq_zero hmer _ hT
  simp only [hres] at h
  have hsum : D.degree = ∑ P ∈ D.support ∪ hB.toFinset, D P := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset Finset.subset_union_left fun P _ hP => by simpa using hP
  rw [hsum]
  exact_mod_cast h

private lemma degree_eq_degree {S : Surf} {a b : S.C → ℂ} {p : ℤ} {D E : S.C →₀ ℤ}
    (ha : S.IsDiv p a D) (hb : S.IsDiv p b E) : D.degree = E.degree := by
  have h := ha.mul hb.inv
  rw [add_neg_cancel] at h
  have h0 := degree_eq_zero h
  have e : D = (D + -E) + E := by abel
  rw [e, map_add, h0, zero_add]

end SurfaceResidueTheorem

theorem integrationByPartsLemmas_holds : IntegrationByPartsLemmasOf := fun {_} =>
  ⟨SurfaceResidueTheorem.int_delBar_eq_zero, SurfaceResidueTheorem.int_del_eq_zero, SurfaceResidueTheorem.integral_mul_delBar_eq_neg,
    SurfaceResidueTheorem.int_mul_del_eq, SurfaceResidueTheorem.stokes_of_poles, SurfaceResidueTheorem.sum_res_eq_zero,
    SurfaceResidueTheorem.degree_eq_zero, SurfaceResidueTheorem.degree_eq_degree⟩

end AbcNumberFields.Torelli
