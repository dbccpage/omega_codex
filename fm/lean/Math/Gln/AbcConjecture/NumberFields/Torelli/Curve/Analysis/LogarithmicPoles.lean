import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace LogarithmicPoleFunctions

variable {S : Surf}

private lemma surfaceContDiffAt_of_logFn {h : S.C → ℂ} {m : S.C →₀ ℂ} {P : S.C} (hh : S.LogFn h m) (h0 : m P = 0) :
    S.SurfaceContDiffAt 2 0 0 h P := by
  obtain ⟨u, hu, he⟩ := hh P
  unfold Surf.SurfaceContDiffAt
  rw [Surf.chartCoeff_type_zero_zero]
  refine hu.congr_of_eventuallyEq (he.mono fun z hz => ?_)
  have := hz (Or.inr h0)
  rw [h0, zero_mul, zero_add] at this
  exact this

private lemma logFn_zero_iff {h : S.C → ℂ} : S.LogFn h 0 ↔ ∀ P, S.SurfaceContDiffAt 2 0 0 h P := by
  refine ⟨fun hh P => surfaceContDiffAt_of_logFn hh (Finsupp.zero_apply), fun hc P => ⟨fun z => h (S.loc P z), ?_, ?_⟩⟩
  · have := hc P
    unfold Surf.SurfaceContDiffAt at this
    rwa [Surf.chartCoeff_type_zero_zero] at this
  · exact Eventually.of_forall fun z _ => by simp

private lemma add_of {h k : S.C → ℂ} {m n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n)
    (e : ∀ P, m P + n P = 0 → m P = 0) : S.LogFn (fun P => h P + k P) (m + n) := by
  intro P
  obtain ⟨u, hu, hu'⟩ := hh P
  obtain ⟨v, hv, hv'⟩ := hk P
  refine ⟨fun z => u z + v z, hu.add hv, ?_⟩
  filter_upwards [hu', hv'] with z h1 h2 hz
  have hz' : (z ≠ S.pt P ∨ m P = 0) ∧ (z ≠ S.pt P ∨ n P = 0) := by
    rcases hz with hz | hz
    · exact ⟨Or.inl hz, Or.inl hz⟩
    · rw [Finsupp.add_apply] at hz
      have hm := e P hz
      rw [hm, zero_add] at hz
      exact ⟨Or.inr hm, Or.inr hz⟩
  rw [h1 hz'.1, h2 hz'.2, Finsupp.add_apply]
  ring

private lemma add'_of {h k : S.C → ℂ} {m n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n) :
    ∃ u, S.LogFn u (m + n) ∧ ∀ P, m P = 0 → n P = 0 → u P = h P + k P := by
  classical
  unfold Surf.LogFn at hh hk
  choose u hu hu' using hh
  choose v hv hv' using hk
  refine ⟨fun Q => if m Q + n Q = 0 ∧ m Q ≠ 0 then u Q (S.pt Q) + v Q (S.pt Q) else h Q + k Q,
    fun P => ⟨fun z => u P z + v P z, (hu P).add (hv P), ?_⟩, fun P hm hn => by simp [hm]⟩
  have h1 : ∀ᶠ z in 𝓝 (S.pt P), S.loc P z ∉ (m.support : Set S.C) \ {P} := by
    have : ((m.support : Set S.C) \ {P})ᶜ ∈ 𝓝 P :=
      (m.support.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    rw [← Surf.map_loc_nhds P] at this
    exact Filter.mem_map.1 this
  have h2 : ∀ᶠ z in 𝓝 (S.pt P), z ≠ S.pt P → S.loc P z ≠ P := by
    have : ({P}ᶜ : Set S.C) ∈ 𝓝[≠] P := self_mem_nhdsWithin
    rw [← Surf.map_loc_nhdsNE P] at this
    exact eventually_nhdsWithin_iff.1 (Filter.mem_map.1 this)
  filter_upwards [hu' P, hv' P, h1, h2] with z e1 e2 e3 e4 hz
  by_cases hzp : z = S.pt P
  · subst hzp
    have hz0 : m P + n P = 0 := by
      rcases hz with hz | hz
      · exact absurd rfl hz
      · simpa using hz
    rw [Surf.loc_pt] at e1 e2 ⊢
    rw [Finsupp.add_apply, hz0, zero_mul, zero_add]
    by_cases hm : m P = 0
    · have hn : n P = 0 := by rwa [hm, zero_add] at hz0
      rw [ite_eq_right_of_eq_false _ _ (by simp [hm]), e1 (Or.inr hm), e2 (Or.inr hn), hm, hn]
      ring
    · rw [ite_eq_left_of_eq_true _ _ (by simp [hm])]
  · have hmz : m (S.loc P z) = 0 := by
      by_contra hc
      exact e3 ⟨by simpa using hc, e4 hzp⟩
    rw [ite_eq_right_of_eq_false _ _ (by simp [hmz]), e1 (Or.inl hzp), e2 (Or.inl hzp), Finsupp.add_apply]
    ring

private lemma const_mul_of {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (r : ℂ) :
    S.LogFn (fun P => r * h P) (r • m) := by
  intro P
  obtain ⟨u, hu, hu'⟩ := hh P
  refine ⟨fun z => r * u z, contDiffAt_const.mul hu, ?_⟩
  filter_upwards [hu'] with z e hz
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases h0 : z ≠ S.pt P ∨ m P = 0
  · rw [e h0]
    ring
  · simp only [not_or, not_not] at h0
    have hr : r = 0 := by
      rcases hz with hz | hz
      · exact absurd h0.1 hz
      · rw [Finsupp.smul_apply, smul_eq_mul] at hz
        exact (mul_eq_zero.1 hz).resolve_right h0.2
    simp [hr]

private lemma bound_of {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (P : S.C) :
    ∃ A, 0 ≤ A ∧ ∀ᶠ z in 𝓝[≠] S.pt P, ContinuousAt (fun w => h (S.loc P w)) z ∧
      ‖h (S.loc P z)‖ ≤ A / ‖z - S.pt P‖ := by
  obtain ⟨u, hu, hu'⟩ := hh P
  have hc : ∀ᶠ z in 𝓝 (S.pt P), ContinuousAt u z :=
    (hu.eventually (by simp)).mono fun z hz => hz.continuousAt
  have hb : ∀ᶠ z in 𝓝 (S.pt P), ‖u z‖ ≤ ‖u (S.pt P)‖ + 1 :=
    (hu.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have hr : ∀ᶠ z in 𝓝 (S.pt P), ‖z - S.pt P‖ ≤ 1 := by
    filter_upwards [closedBall_mem_nhds (S.pt P) one_pos] with z hz
    simpa [dist_eq_norm] using hz
  refine ⟨2 * ‖m P‖ + (‖u (S.pt P)‖ + 1), by positivity, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 hu'), nhdsWithin_le_nhds hc,
    nhdsWithin_le_nhds hb, nhdsWithin_le_nhds hr, self_mem_nhdsWithin] with z e hcz hbz hrz hz
  have hz' : z - S.pt P ≠ 0 := sub_ne_zero.2 hz
  have hpos : 0 < ‖z - S.pt P‖ := norm_pos_iff.2 hz'
  have hnear : (fun w => h (S.loc P w)) =ᶠ[𝓝 z]
      fun w => m P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ) + u w := by
    filter_upwards [e, isOpen_ne.mem_nhds hz] with w hw hwp using hw (Or.inl hwp)
  refine ⟨ContinuousAt.congr ?_ hnear.symm, ?_⟩
  · have h0 : ‖z - S.pt P‖ ^ 2 ≠ 0 := by positivity
    have h2 : ContinuousAt (fun w : ℂ => Real.log (‖w - S.pt P‖ ^ 2)) z :=
      ContinuousAt.log (by fun_prop) h0
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2)).add hcz
  · have hq := hnear.eq_of_nhds
    rw [hq]
    have hl := Real.abs_log_mul_self_lt _ hpos hrz
    rw [abs_mul, abs_of_pos hpos] at hl
    have hlog : |Real.log (‖z - S.pt P‖ ^ 2)| ≤ 2 / ‖z - S.pt P‖ := by
      rw [Real.log_pow]
      push_cast
      rw [abs_mul, abs_two, le_div_iff₀ hpos]
      nlinarith
    have hu1 : ‖u z‖ ≤ (‖u (S.pt P)‖ + 1) / ‖z - S.pt P‖ := by
      rw [le_div_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left hrz (norm_nonneg (u z))]
    calc ‖m P * (Real.log (‖z - S.pt P‖ ^ 2) : ℂ) + u z‖
        ≤ ‖m P‖ * |Real.log (‖z - S.pt P‖ ^ 2)| + ‖u z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖m P‖ * (2 / ‖z - S.pt P‖) + (‖u (S.pt P)‖ + 1) / ‖z - S.pt P‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hlog (norm_nonneg _)) hu1
      _ = (2 * ‖m P‖ + (‖u (S.pt P)‖ + 1)) / ‖z - S.pt P‖ := by
          field_simp

private lemma chartCoeff_laplacian_of_logFn {k : S.C → ℂ} {n : S.C →₀ ℂ} (hk : S.LogFn k n) (P : S.C) :
    ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v (S.pt P) ∧
      ∀ᶠ z in 𝓝 (S.pt P), z ≠ S.pt P → S.rd 1 1 (S.lap k) P z = dzBar (dz v) z := by
  obtain ⟨v, hv, hv'⟩ := hk P
  refine ⟨v, hv, ?_⟩
  have hT : (chartAt ℂ P).target ∈ 𝓝 (S.pt P) :=
    (chartAt ℂ P).open_target.mem_nhds (Surf.pt_mem P)
  filter_upwards [eventually_eventually_nhds.2 hv',
    eventually_eventually_nhds.2 (hv.eventually (by simp)), hT] with z e hcz hz hzp
  have hne : ∀ᶠ w in 𝓝 z, w ≠ S.pt P := isOpen_ne.mem_nhds hzp
  have E : (fun w => k (S.loc P w)) =ᶠ[𝓝 z]
      fun w => n P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ) + v w := by
    filter_upwards [e, hne] with w hw hwp using hw (Or.inl hwp)
  have E2 : dz (fun w => k (S.loc P w)) =ᶠ[𝓝 z]
      dz fun w => n P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ) + v w :=
    E.eventuallyEq_nhds.mono fun w hw => wirtingerDz_congr hw
  have E3 : dz (fun w => n P * (Real.log (‖w - S.pt P‖ ^ 2) : ℂ) + v w) =ᶠ[𝓝 z]
      fun w => n P * (w - S.pt P)⁻¹ + dz v w := by
    filter_upwards [hne, hcz] with w hw hvw
    have hd : DifferentiableAt ℂ (fun u : ℂ => u - S.pt P) w := differentiableAt_id.sub_const _
    have hw' : w - S.pt P ≠ 0 := sub_ne_zero.2 hw
    have hl : DifferentiableAt ℝ (fun u : ℂ => (Real.log (‖u - S.pt P‖ ^ 2) : ℂ)) w := by
      have : DifferentiableAt ℝ (fun u : ℂ => Real.log (‖u - S.pt P‖ ^ 2)) w :=
        ((differentiableAt_id.sub_const _).norm_sq (𝕜 := ℂ)).log (by positivity)
      exact Complex.ofRealCLM.differentiableAt.comp w this
    rw [wirtingerDz_add (hl.const_mul _) (hvw.differentiableAt (by simp)), wirtingerDz_const_mul,
      wirtingerDz_log_normSq hd hw']
    simp
  have hs : DifferentiableAt ℂ (fun w : ℂ => w - S.pt P) z := differentiableAt_id.sub_const _
  have hh1 : DifferentiableAt ℂ (fun w => n P * (w - S.pt P)⁻¹) z :=
    (hs.inv (sub_ne_zero.2 hzp)).const_mul _
  have hd2 : DifferentiableAt ℝ (dz v) z :=
    (contDiffAt_wirtingerDz (f := v) (n := 1) (by simpa using hcz.self_of_nhds)).differentiableAt (by simp)
  show S.pull 1 1 (S.lap k) (S.loc P) z = _
  rw [(Surf.param_loc P).pull_lap hz, dzBar_congr E2, dzBar_congr E3,
    dzBar_add (hh1.restrictScalars ℝ) hd2, dzBar_eq_zero_of_holomorphic hh1, zero_add]

private lemma intble_mul_of {h b : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m)
    (hb : ∀ P, ∃ B, ∀ᶠ z in 𝓝[≠] S.pt P,
      ContinuousAt (S.rd 1 1 b P) z ∧ ‖S.rd 1 1 b P z‖ ≤ B) :
    S.AreaIntegrable fun P => h P * b P := by
  refine Surf.intble_of_pole fun P => ?_
  obtain ⟨A, hA, hA'⟩ := bound_of hh P
  obtain ⟨B, hB⟩ := hb P
  have hrd : S.rd 1 1 (fun Q => h Q * b Q) P = fun z => h (S.loc P z) * S.rd 1 1 b P z :=
    funext fun z => Surf.pull_fun_mul
  refine ⟨A * max B 0, ?_⟩
  filter_upwards [hA', hB] with z ⟨c1, b1⟩ ⟨c2, b2⟩
  rw [hrd]
  refine ⟨c1.mul c2, ?_⟩
  rw [norm_mul, mul_div_right_comm]
  exact mul_le_mul b1 (b2.trans (le_max_left _ _)) (norm_nonneg _)
    (div_nonneg hA (norm_nonneg _))

private lemma intble_mul {h b : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m)
    (hb : ∀ P, S.SurfaceContDiffAt 0 1 1 b P) : S.AreaIntegrable fun P => h P * b P := by
  refine intble_mul_of hh fun P => ?_
  have hT : (chartAt ℂ P).target ∈ 𝓝 (S.pt P) :=
    (chartAt ℂ P).open_target.mem_nhds (Surf.pt_mem P)
  have hc : ∀ᶠ z in 𝓝 (S.pt P), ContinuousAt (S.rd 1 1 b P) z := by
    filter_upwards [hT] with z hz
    exact (((Surf.param_loc P).surfaceContDiffAt_iff_contDiffAt_pull hz).1 (hb _)).continuousAt
  refine ⟨‖S.rd 1 1 b P (S.pt P)‖ + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hc,
    nhdsWithin_le_nhds (hc.self_of_nhds.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _)))]
    with z h1 h2 using ⟨h1, h2.le⟩

private lemma intble_lap {h k : S.C → ℂ} {m n : S.C →₀ ℂ} (hh : S.LogFn h m)
    (hk : S.LogFn k n) : S.AreaIntegrable fun P => h P * S.lap k P := by
  refine intble_mul_of hh fun P => ?_
  obtain ⟨v, hv, hv'⟩ := chartCoeff_laplacian_of_logFn hk P
  have hc : ∀ᶠ z in 𝓝 (S.pt P), ContinuousAt (dzBar (dz v)) z := by
    filter_upwards [hv.eventually (by simp)] with z hz
    exact (contDiffAt_dzBar (f := dz v) (n := 0)
      (by simpa using contDiffAt_wirtingerDz (f := v) (n := 1) (by simpa using hz))).continuousAt
  refine ⟨‖dzBar (dz v) (S.pt P)‖ + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 hv'), nhdsWithin_le_nhds hc,
    nhdsWithin_le_nhds (hc.self_of_nhds.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))),
    self_mem_nhdsWithin] with z e h1 h2 hz
  have E : S.rd 1 1 (S.lap k) P =ᶠ[𝓝 z] dzBar (dz v) := by
    filter_upwards [e, isOpen_ne.mem_nhds hz] with w hw hwp using hw hwp
  exact ⟨h1.congr E.symm, by rw [E.eq_of_nhds]; exact h2.le⟩

end LogarithmicPoleFunctions

open LogarithmicPoleFunctions in
theorem logSingularFunctionLemmas_holds : LogSingularFunctionLemmasOf := by
  intro
  exact ⟨logFn_zero_iff, fun hh h0 => surfaceContDiffAt_of_logFn hh h0, add_of, add'_of, const_mul_of, intble_mul,
    intble_lap⟩

end AbcNumberFields.Torelli
