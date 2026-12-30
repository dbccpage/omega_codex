import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace SurfaceGreenFormulas
private theorem eventually_nhds_of_punctured {p : ℂ → Prop} {c : ℂ} (h : ∀ᶠ z in 𝓝[≠] c, p z) :
    ∀ᶠ z in 𝓝[≠] c, ∀ᶠ w in 𝓝 z, p w := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr h, self_mem_nhdsWithin] with z hz hzc
  rwa [isOpen_compl_singleton.nhdsWithin_eq hzc] at hz

private theorem local_derivs {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (P : S.C) :
    ∃ u : ℂ → ℂ, ContDiffAt ℝ 2 u (S.pt P) ∧ ∀ᶠ z in 𝓝[≠] S.pt P,
      ContinuousAt (fun w => h (S.loc P w)) z ∧
      dz (fun w => h (S.loc P w)) z = m P / (z - S.pt P) + dz u z ∧
      dzBar (fun w => h (S.loc P w)) z = m P / conj (z - S.pt P) + dzBar u z ∧
      ContinuousAt (dz u) z ∧ ContinuousAt (dzBar u) z := by
  obtain ⟨u, hu, he⟩ := hh P
  refine ⟨u, hu, ?_⟩
  have h1 := eventually_nhds_of_punctured (eventually_nhdsWithin_of_eventually_nhds he)
  filter_upwards [h1, eventually_nhdsWithin_of_eventually_nhds (hu.eventually (by simp)),
    self_mem_nhdsWithin] with z hz hu2 hzc
  have hzc : z ≠ S.pt P := hzc
  have hz1 : (fun w => h (S.loc P w)) =ᶠ[𝓝 z]
      fun w => m P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ) + u w := by
    filter_upwards [hz, eventually_ne_nhds hzc] with w hw hwc using hw (Or.inl hwc)
  have hzc' : z - S.pt P ≠ 0 := sub_ne_zero.mpr hzc
  have hlr : DifferentiableAt ℝ (fun w : ℂ => Real.log (‖w - S.pt P‖ ^ 2)) z :=
    ((differentiableAt_id.sub_const _).norm_sq ℝ).log (by positivity)
  have hl : DifferentiableAt ℝ (fun w : ℂ => (Real.log (‖w - S.pt P‖ ^ 2) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hlr
  have hd : DifferentiableAt ℝ (fun w : ℂ => m P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ)) z :=
    hl.const_mul _
  have hdu : DifferentiableAt ℝ u z := hu2.differentiableAt (by simp)
  have hdz : dz (fun w : ℂ => (Real.log (‖w - S.pt P‖ ^ 2) : ℂ)) z = 1 / (z - S.pt P) := by
    rw [wirtingerDz_log_normSq (f := fun w => w - S.pt P) (by fun_prop) hzc']
    simp
  refine ⟨?_, ?_, ?_, (contDiffAt_wirtingerDz (n := 1) hu2).continuousAt,
    (contDiffAt_dzBar (n := 1) hu2).continuousAt⟩
  · exact ((hd.add hdu).continuousAt).congr_of_eventuallyEq hz1
  · rw [wirtingerDz_congr hz1, wirtingerDz_add hd hdu, wirtingerDz_const_mul, hdz]
    ring
  · have hc : (fun w : ℂ => (Real.log (‖w - S.pt P‖ ^ 2) : ℂ)) =
        fun w => conj ((Real.log (‖w - S.pt P‖ ^ 2) : ℂ)) := by
      funext w; rw [Complex.conj_ofReal]
    rw [dzBar_congr hz1, dzBar_add hd hdu, dzBar_const_mul, hc, dzBar_conj, hdz]
    simp [div_eq_mul_inv]

private theorem local_form {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (P : S.C) :
    ∃ u : ℂ → ℂ, ContDiffAt ℝ 2 u (S.pt P) ∧
      (∀ᶠ z in 𝓝[≠] S.pt P, (fun w => h (S.loc P w)) =ᶠ[𝓝 z]
        fun w => m P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ) + u w) ∧
      S.rd 1 0 (S.del 0 h) P =ᶠ[𝓝[≠] S.pt P] fun z => m P / (z - S.pt P) + dz u z := by
  obtain ⟨u, hu, he⟩ := hh P
  have h1 : ∀ᶠ z in 𝓝[≠] S.pt P, (fun w => h (S.loc P w)) =ᶠ[𝓝 z]
      fun w => m P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ) + u w := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.mpr he),
      self_mem_nhdsWithin] with z hz hzc
    filter_upwards [hz, eventually_ne_nhds (show z ≠ S.pt P from hzc)] with w hw hwc
      using hw (Or.inl hwc)
  have h2 : ∀ᶠ z in 𝓝 (S.pt P), ContDiffAt ℝ 2 u z := hu.eventually (by simp)
  refine ⟨u, hu, h1, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Surf.chartCoeff_del_eventuallyEq_dz (S := S) (P := P) (a := h) (q := 0)),
    h1, eventually_nhdsWithin_of_eventually_nhds h2, self_mem_nhdsWithin] with z hz hz1 hz2 hzc
  have hzc' : z - S.pt P ≠ 0 := sub_ne_zero.mpr hzc
  have hd : DifferentiableAt ℝ (fun w : ℂ => m P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ)) z := by
    have : DifferentiableAt ℝ (fun w : ℂ => Real.log (‖w - S.pt P‖ ^ 2)) z :=
      ((differentiableAt_id.sub_const _).norm_sq ℝ).log (by positivity)
    exact (ofRealCLM.differentiableAt.comp z this).const_mul _
  rw [hz, Surf.chartCoeff_type_zero_zero, wirtingerDz_congr hz1, wirtingerDz_add hd (hz2.differentiableAt (by simp)), wirtingerDz_const_mul,
    wirtingerDz_log_normSq (f := fun w => w - S.pt P) (by fun_prop) hzc']
  simp [div_eq_mul_inv]

private theorem isDiv_logFn {S : Surf} {a : S.C → ℂ} {D : S.C →₀ ℤ} (ha : S.IsDiv 0 a D)
    (hn : S.Nice 0 a) :
    S.LogFn (fun P => (Real.log (‖a P‖ ^ 2) : ℝ)) (D.mapRange (↑) Int.cast_zero) ∧
      ∀ P, D P = 0 → S.lap (fun P => (Real.log (‖a P‖ ^ 2) : ℝ)) P = 0 := by
  have hl : ∀ {g : ℂ → ℂ} {c : ℂ}, AnalyticAt ℂ g c → g c ≠ 0 →
      ContDiffAt ℝ 2 (fun z => (Real.log (‖g z‖ ^ 2) : ℂ)) c := fun hg hgc =>
    ofRealCLM.contDiff.contDiffAt.comp _
      ((hg.contDiffAt.restrict_scalars ℝ).norm_sq ℝ |>.log (by positivity))
  have h0 : ∀ P, D P = 0 → AnalyticAt ℂ (S.rd 0 0 a P) (S.pt P) ∧ S.rd 0 0 a P (S.pt P) ≠ 0 := by
    intro P hP
    have hord : S.ord 0 a P = 0 := by rw [ha.2 P, hP]; rfl
    have hhol : S.HolAt 0 a P := hn.2 P (by rw [hord])
    refine ⟨hhol, ?_⟩
    rw [Surf.chartCoeff_center]
    intro h0
    have := hhol.ord_pos_iff.mpr h0
    rw [hord] at this
    exact lt_irrefl _ this
  refine ⟨fun P => ?_, fun P hP => ?_⟩
  · by_cases hP : D P = 0
    · obtain ⟨hf, hfc⟩ := h0 P hP
      refine ⟨fun z => (Real.log (‖S.rd 0 0 a P z‖ ^ 2) : ℂ), hl hf hfc, Eventually.of_forall
        fun z _ => ?_⟩
      simp [hP, Surf.chartCoeff_type_zero_zero]
    · have hmer : MeromorphicAt (S.rd 0 0 a P) (S.pt P) := ha.1 P
      obtain ⟨g, hg, hgc, he⟩ := (meromorphicOrderAt_eq_int_iff hmer).mp (ha.2 P)
      refine ⟨fun z => (Real.log (‖g z‖ ^ 2) : ℂ), hl hg hgc, ?_⟩
      have hne : ∀ᶠ z in 𝓝 (S.pt P), g z ≠ 0 := hg.continuousAt.eventually_ne hgc
      filter_upwards [(eventually_nhdsWithin_iff).mp he, hne] with z hz hgz hor
      have hzc : z ≠ S.pt P := by simpa [hP] using hor
      have hz' := hz hzc
      rw [Surf.chartCoeff_type_zero_zero] at hz'
      simp only at hz'
      have hzc' : ‖z - S.pt P‖ ≠ 0 := by simpa [sub_eq_zero] using hzc
      rw [hz', smul_eq_mul, norm_mul, norm_zpow, Finsupp.mapRange_apply, Real.log_pow,
        Real.log_pow, Real.log_pow, Real.log_mul (zpow_ne_zero _ hzc') (norm_ne_zero_iff.mpr hgz), Real.log_zpow]
      push_cast
      ring
  · obtain ⟨hf, hfc⟩ := h0 P hP
    rw [← Surf.chartCoeff_center 1 1 (S.lap _) P, Surf.rd, (Surf.param_loc P).pull_lap (Surf.pt_mem P)]
    have he : (dz fun u => ((Real.log (‖a (S.loc P u)‖ ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 (S.pt P)]
        fun z => deriv (S.rd 0 0 a P) z / S.rd 0 0 a P z := by
      filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hfc] with z hz hz0
      rw [← wirtingerDz_log_normSq hz.differentiableAt hz0, Surf.chartCoeff_type_zero_zero]
    rw [dzBar_congr he]
    exact dzBar_eq_zero_of_holomorphic ((hf.deriv.differentiableAt).div hf.differentiableAt hfc)

variable [UptoLogFn]

private theorem int_lap {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) :
    S.int (S.lap h) = -π * m.sum fun _ r => r := by
  have hc : ∀ P ∉ m.support, S.SurfaceContDiffAt 1 1 0 (S.del 0 h) P := fun P hP =>
    (hh.surfaceContDiffAt_two_of_logFn (Finsupp.notMem_support_iff.mp hP)).del (n := 1)
  have hm : ∀ P ∈ m.support, S.PoleAt 1 (S.del 0 h) P (fun z => m P / (z - S.pt P)) := by
    intro P _
    obtain ⟨u, hu, -, he⟩ := local_form hh P
    exact ⟨by fun_prop, dz u, contDiffAt_wirtingerDz (n := 1) hu, he⟩
  have := (Surf.stokes_poles m.support hc _ hm).2
  rw [show S.lap h = S.delBar₂ 1 (S.del 0 h) from rfl, this]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  simpa using planeResidue_div_pow (g := fun _ => m P) (c := S.pt P) analyticAt_const 0

omit [UptoLogFn] in
private theorem areaIntegrable_delBar_mul_del {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ}
    {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n) (hd : Disjoint m.support n.support) :
    S.AreaIntegrable fun P => S.delBar₂ 0 h P * S.del 0 k P := by
  apply Surf.intble_of_pole
  intro P
  have hmn : m P * n P = 0 := by
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    exact Finset.disjoint_left.mp hd (Finsupp.mem_support_iff.mpr h1) (Finsupp.mem_support_iff.mpr h2)
  obtain ⟨u, hu, hU⟩ := local_derivs hh P
  obtain ⟨v, hv, hV⟩ := local_derivs hk P
  have hrd : S.rd 1 1 (fun Q => S.delBar₂ 0 h Q * S.del 0 k Q) P =ᶠ[𝓝 (S.pt P)]
      fun z => dzBar (fun w => h (S.loc P w)) z * dz (fun w => k (S.loc P w)) z := by
    have h1 := Surf.chartCoeff_mul (S := S) (P := P) (a := S.delBar₂ 0 h) (b := S.del 0 k)
      (p := 0) (q := 1) (p' := 1) (q' := 0)
    simp only [zero_add, add_zero] at h1
    filter_upwards [h1, Surf.chartCoeff_delBar (S := S) (P := P) (a := h) (p := 0),
      Surf.chartCoeff_del_eventuallyEq_dz (S := S) (P := P) (a := k) (q := 0)] with z h1 h2 h3
    rw [h1, Pi.mul_apply, h2, h3, Surf.chartCoeff_type_zero_zero, Surf.chartCoeff_type_zero_zero]
  set B := ‖dzBar u (S.pt P)‖ + 1
  set C := ‖dz v (S.pt P)‖ + 1
  have hB : ∀ᶠ z in 𝓝 (S.pt P), ‖dzBar u z‖ ≤ B :=
    ((contDiffAt_dzBar (n := 1) hu).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun _ hz => hz.le
  have hC : ∀ᶠ z in 𝓝 (S.pt P), ‖dz v z‖ ≤ C :=
    ((contDiffAt_wirtingerDz (n := 1) hv).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun _ hz => hz.le
  have h1 : ∀ᶠ z in 𝓝 (S.pt P), ‖z - S.pt P‖ ≤ 1 :=
    Filter.mem_of_superset (closedBall_mem_nhds (S.pt P) one_pos) fun z hz => by rwa [mem_closedBall, dist_eq_norm] at hz
  refine ⟨‖m P‖ * C + ‖n P‖ * B + B * C, ?_⟩
  filter_upwards [hU, hV, eventually_nhds_of_punctured hU, eventually_nhds_of_punctured hV,
    eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.mpr hrd),
    eventually_nhdsWithin_of_eventually_nhds hB, eventually_nhdsWithin_of_eventually_nhds hC,
    eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin]
    with z hUz hVz hUn hVn hrdz hBz hCz h1z hzc
  have hzc : z ≠ S.pt P := hzc
  have hx : z - S.pt P ≠ 0 := sub_ne_zero.mpr hzc
  have hr : 0 < ‖z - S.pt P‖ := norm_pos_iff.mpr hx
  constructor
  · have e : S.rd 1 1 (fun Q => S.delBar₂ 0 h Q * S.del 0 k Q) P =ᶠ[𝓝 z]
        fun w => (m P / conj (w - S.pt P) + dzBar u w) * (n P / (w - S.pt P) + dz v w) := by
      filter_upwards [hrdz, hUn, hVn] with w hw hUw hVw
      rw [hw, hUw.2.2.1, hVw.2.1]
    refine ContinuousAt.congr_of_eventuallyEq ?_ e
    refine ContinuousAt.mul (ContinuousAt.add ?_ hUz.2.2.2.2) (ContinuousAt.add ?_ hVz.2.2.2.1)
    · exact continuousAt_const.div (Complex.continuous_conj.continuousAt.comp
        (continuousAt_id.sub continuousAt_const)) ((map_ne_zero _).mpr hx)
    · exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) hx
  · rw [hrdz.self_of_nhds, hUz.2.2.1, hVz.2.1]
    have e : (m P / conj (z - S.pt P) + dzBar u z) * (n P / (z - S.pt P) + dz v z) =
        m P * n P * ((conj (z - S.pt P))⁻¹ * (z - S.pt P)⁻¹) +
          (m P * dz v z / conj (z - S.pt P) + n P * dzBar u z / (z - S.pt P) + dzBar u z * dz v z) := by
      ring
    rw [e, hmn, zero_mul, zero_add]
    calc _ ≤ ‖m P * dz v z / conj (z - S.pt P)‖ + ‖n P * dzBar u z / (z - S.pt P)‖ +
            ‖dzBar u z * dz v z‖ := norm_add₃_le
      _ = ‖m P‖ * ‖dz v z‖ / ‖z - S.pt P‖ + ‖n P‖ * ‖dzBar u z‖ / ‖z - S.pt P‖ +
            ‖dzBar u z‖ * ‖dz v z‖ := by simp only [norm_div, norm_mul, Complex.norm_conj]
      _ ≤ ‖m P‖ * C / ‖z - S.pt P‖ + ‖n P‖ * B / ‖z - S.pt P‖ + B * C := by gcongr
      _ ≤ (‖m P‖ * C + ‖n P‖ * B + B * C) / ‖z - S.pt P‖ := by
        rw [add_div, add_div]
        gcongr
        exact le_div_self (by positivity) hr h1z

omit [UptoLogFn] in
private theorem tendsto_sub_mul_logFn {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m)
    (P : S.C) :
    Tendsto (fun w => (w - S.pt P) * h (S.loc P w)) (𝓝[≠] S.pt P) (𝓝 0) := by
  obtain ⟨u, hu, he⟩ := hh P
  have hlog : Tendsto (fun w : ℂ => (w - S.pt P) * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ))
      (𝓝 (S.pt P)) (𝓝 0) := by
    have hx : Tendsto (fun w : ℂ => ‖w - S.pt P‖ * Real.log ‖w - S.pt P‖) (𝓝 (S.pt P)) (𝓝 0) := by
      have := ((Real.continuous_mul_log.comp
        (continuous_norm.comp (continuous_sub_right (S.pt P)))).tendsto (S.pt P))
      simpa [Function.comp_def] using this
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (hx.const_mul 2).norm.congr' (Eventually.of_forall fun w => ?_) |>.trans ?_
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.log_pow, abs_norm, Nat.cast_ofNat]
      rw [abs_two]
      ring
    · simp
  have hu0 : Tendsto (fun w : ℂ => (w - S.pt P) * u w) (𝓝 (S.pt P)) (𝓝 0) := by
    have := ((continuous_sub_right (S.pt P)).continuousAt.mul hu.continuousAt).tendsto
    rw [Pi.mul_apply, sub_self, zero_mul] at this
    exact this
  have := (hlog.const_mul (m P)).add hu0
  rw [mul_zero, add_zero] at this
  refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he, self_mem_nhdsWithin] with w hw hwc
  rw [hw (Or.inl hwc)]
  ring

private theorem hasRes_mul_del {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ}
    {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n) (hd : Disjoint m.support n.support)
    (P : S.C) : S.HasRes (fun Q => h Q * S.del 0 k Q) P (n P * h P) := by
  obtain ⟨u, -, hU⟩ := local_derivs hh P
  obtain ⟨v, hv, hV⟩ := local_derivs hk P
  have hrd : S.rd 1 0 (fun Q => h Q * S.del 0 k Q) P =ᶠ[𝓝 (S.pt P)]
      fun w => h (S.loc P w) * dz (fun w' => k (S.loc P w')) w := by
    have h1 := Surf.chartCoeff_mul (S := S) (P := P) (a := h) (b := S.del 0 k) (p := 0) (q := 0) (p' := 1)
      (q' := 0)
    simp only [zero_add, add_zero] at h1
    filter_upwards [h1, Surf.chartCoeff_del_eventuallyEq_dz (S := S) (P := P) (a := k) (q := 0)] with w hw hw'
    rw [hw, Pi.mul_apply, hw', Surf.chartCoeff_type_zero_zero, Surf.chartCoeff_type_zero_zero]
  have hdv : ContinuousAt (dz v) (S.pt P) := (contDiffAt_wirtingerDz (n := 1) hv).continuousAt
  refine HasResC.congr (f := fun w => h (S.loc P w) * (n P / (w - S.pt P) + dz v w)) ?_ ?_
  · refine hasResC_of_tendsto ?_ ?_
    · filter_upwards [hU, hV, self_mem_nhdsWithin] with w hw hw' hwc
      have hwc' : w - S.pt P ≠ 0 := sub_ne_zero.mpr hwc
      exact hw.1.mul ((continuousAt_const.div (continuousAt_id.sub continuousAt_const) hwc').add
        hw'.2.2.2.1)
    · have T2 : Tendsto (fun w => n P * h (S.loc P w)) (𝓝[≠] S.pt P) (𝓝 (n P * h P)) := by
        by_cases hn : n P = 0
        · simp [hn]
        · have hm : m P = 0 := by
            by_contra hm
            exact Finset.disjoint_left.mp hd (Finsupp.mem_support_iff.mpr hm)
              (Finsupp.mem_support_iff.mpr hn)
          have hc : ContinuousAt (fun w => h (S.loc P w)) (S.pt P) := by
            have := hh.surfaceContDiffAt_two_of_logFn hm
            rw [Surf.SurfaceContDiffAt, Surf.chartCoeff_type_zero_zero] at this
            exact this.continuousAt
          have hc := hc.tendsto
          simp only [Surf.loc_pt] at hc
          exact (hc.mono_left nhdsWithin_le_nhds).const_mul _
      have := T2.add ((tendsto_sub_mul_logFn hh P).mul (hdv.tendsto.mono_left nhdsWithin_le_nhds))
      rw [zero_mul, add_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hwc
      have hwc' : w - S.pt P ≠ 0 := sub_ne_zero.mpr hwc
      field_simp
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds hrd, hV] with w hw hw'
    rw [hw, hw'.2.1]

private theorem first_green {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ}
    {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n) (hd : Disjoint m.support n.support) :
    S.int (fun P => h P * S.lap k P) + S.int (fun P => S.delBar₂ 0 h P * S.del 0 k P) =
      -π * n.sum fun P r => r * h P := by
  classical
  have hc : ∀ P ∉ m.support ∪ n.support, S.SurfaceContDiffAt 1 1 0 (fun Q => h Q * S.del 0 k Q) P := by
    intro P hP
    simp only [Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hP
    exact ((hh.surfaceContDiffAt_two_of_logFn hP.1).of_le (by norm_num)).fun_mul ((hk.surfaceContDiffAt_two_of_logFn hP.2).del (n := 1))
  have heq : S.delBar₂ 1 (fun Q => h Q * S.del 0 k Q) =ᶠ[cofinite]
      fun P => S.delBar₂ 0 h P * S.del 0 k P + h P * S.lap k P := by
    filter_upwards [(m.support ∪ n.support).finite_toSet.eventually_cofinite_notMem] with P hP
    have hP' := hP
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or, Finsupp.mem_support_iff,
      not_not] at hP'
    have := Surf.delBar_mul₂ (p := 0) (p' := 1) ((hh.surfaceContDiffAt_two_of_logFn hP'.1).of_le (by norm_num))
      ((hk.surfaceContDiffAt_two_of_logFn hP'.2).del (n := 1))
    simp only [zero_add] at this
    exact this
  have hi1 := areaIntegrable_delBar_mul_del hh hk hd
  have hi2 := hh.intble_lap hk
  have hs := Surf.stokes (m.support ∪ n.support) hc ((hi1.add hi2).congr heq.symm)
    (fun P => n P * h P) fun P _ => hasRes_mul_del hh hk hd P
  rw [Surf.int_congr heq, Surf.int_add hi1 hi2] at hs
  rw [add_comm, hs]
  congr 1
  refine (Finset.sum_subset Finset.subset_union_right fun P _ hP => ?_).symm
  simp [Finsupp.notMem_support_iff.mp hP]

omit [UptoLogFn] in
private theorem logFn_conj {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) :
    S.LogFn (fun P => conj (h P)) (m.mapRange (starRingEnd ℂ) (map_zero _)) := by
  intro P
  obtain ⟨u, hu, he⟩ := hh P
  refine ⟨fun z => conj (u z), by
    simpa [Function.comp_def] using conjCLE.contDiff.contDiffAt.comp (S.pt P) hu, ?_⟩
  filter_upwards [he] with z hz hor
  rw [Finsupp.mapRange_apply, map_eq_zero] at hor
  rw [hz hor, map_add, map_mul, Complex.conj_ofReal, Finsupp.mapRange_apply]

omit [UptoLogFn] in
private theorem lap_conj {S : Surf} {h : S.C → ℂ} {P : S.C} (hP : S.SurfaceContDiffAt 2 0 0 h P) :
    S.lap (fun Q => conj (h Q)) P = conj (S.lap h P) := by
  have : S.del 0 (fun Q => conj (h Q)) = fun Q => conj (S.delBar₂ 0 h Q) :=
    funext fun Q => Surf.del_conj
  rw [Surf.lap, this, Surf.delBar_conj, Surf.del_delBar_eq_laplacian hP]

private theorem green {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ}
    (hh : S.LogFn h m) (hk : S.LogFn k n) (hd : Disjoint m.support n.support) :
    S.int (fun P => h P * S.lap k P) + π * n.sum (fun P r => r * h P) =
      S.int (fun P => k P * S.lap h P) + π * m.sum fun P r => r * k P := by
  have A := first_green hh hk hd
  have hsupp : ∀ {f : S.C →₀ ℂ}, (f.mapRange (starRingEnd ℂ) (map_zero _)).support = f.support :=
    fun {f} => Finsupp.support_mapRange_of_injective (map_zero _) f (RingHom.injective _)
  have B := first_green (logFn_conj hk) (logFn_conj hh) (by rw [hsupp, hsupp]; exact hd.symm)
  have e1 : S.int (fun P => conj (k P) * S.lap (fun Q => conj (h Q)) P) =
      conj (S.int fun P => k P * S.lap h P) := by
    rw [← Surf.int_conj]
    apply Surf.int_congr
    filter_upwards [m.support.finite_toSet.eventually_cofinite_notMem] with P hP
    rw [lap_conj (hh.surfaceContDiffAt_two_of_logFn (by simpa using hP)), map_mul]
  have e2 : S.int (fun P => S.delBar₂ 0 (fun Q => conj (k Q)) P * S.del 0 (fun Q => conj (h Q)) P) =
      conj (S.int fun P => S.delBar₂ 0 h P * S.del 0 k P) := by
    rw [← Surf.int_conj]
    congr 1
    funext P
    rw [Surf.delBar_conj, Surf.del_conj, map_mul, mul_comm]
  have e3 : (m.mapRange (starRingEnd ℂ) (map_zero _)).sum (fun P r => r * conj (k P)) =
      conj (m.sum fun P r => r * k P) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum, map_sum]
  have B' : S.int (fun P => k P * S.lap h P) + S.int (fun P => S.delBar₂ 0 h P * S.del 0 k P) =
      -π * m.sum fun P r => r * k P := by
    apply (starRingEnd ℂ).injective
    rw [map_add, ← e1, ← e2, B, map_mul, ← e3, map_neg, Complex.conj_ofReal]
  linear_combination A - B'

end SurfaceGreenFormulas

theorem greenFormulaLemmas_holds : GreenFormulaLemmasOf := fun {_} =>
  ⟨SurfaceGreenFormulas.int_lap, SurfaceGreenFormulas.green, SurfaceGreenFormulas.isDiv_logFn⟩

end AbcNumberFields.Torelli
