import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private lemma eventually_finsupp_eq_zero {S : Surf} (D : S.C →₀ ℤ) (P : S.C) :
    ∀ᶠ R in 𝓝[≠] P, D R = 0 :=
  Surf.nhdsNE_le_cofinite P (D.support.eventually_cofinite_notMem.mono fun R hR => by
    simpa using hR)

private lemma eventually_finsupp_eq_zero_nhds {S : Surf} (D : S.C →₀ ℤ) {P : S.C} (hP : D P = 0) :
    ∀ᶠ R in 𝓝 P, D R = 0 :=
  (eventually_nhdsWithin_iff.1 (eventually_finsupp_eq_zero D P)).mono fun R hR => by
    by_cases h : R = P
    · exact h ▸ hP
    · exact hR h

private lemma weak_local {S : Surf} {D : S.C →₀ ℤ} {f β : S.C → ℂ} (hw : S.Weak D f β) (P : S.C) :
    ∃ u : ℂ → ℂ, u (S.pt P) ≠ 0 ∧
      (∀ᶠ z in 𝓝 (S.pt P), ContDiffAt ℝ ∞ u z ∧ u z ≠ 0 ∧ S.rd 0 1 β P z = dzBar u z / u z) ∧
      ∀ᶠ z in 𝓝 (S.pt P), z ≠ S.pt P ∨ D P = 0 → S.rd 0 0 f P z = (z - S.pt P) ^ D P * u z := by
  obtain ⟨u, hu0, h1, h2⟩ := hw.2 P
  have hc : ContinuousAt u (S.pt P) := h1.self_of_nhds.1.continuousAt
  refine ⟨u, hu0, (h1.and (hc.eventually_ne hu0)).mono fun z hz => ⟨hz.1.1, hz.2, hz.1.2⟩, ?_⟩
  simpa only [Surf.chartCoeff_type_zero_zero] using h2

private lemma chartCoeff_logDeriv {S : Surf} {D : S.C →₀ ℤ} {f : S.C → ℂ} {P : S.C} {u : ℂ → ℂ}
    (hu : ∀ᶠ z in 𝓝 (S.pt P), ContDiffAt ℝ ∞ u z ∧ u z ≠ 0)
    (hf : ∀ᶠ z in 𝓝 (S.pt P), z ≠ S.pt P ∨ D P = 0 → S.rd 0 0 f P z = (z - S.pt P) ^ D P * u z) :
    ∀ᶠ z in 𝓝 (S.pt P), z ≠ S.pt P →
      S.rd 1 0 (fun Q => S.del 0 f Q / f Q) P z = D P * (z - S.pt P)⁻¹ + dz u z / u z := by
  set c := S.pt P
  have e1 : S.rd 1 0 (fun Q => S.del 0 f Q / f Q) P =ᶠ[𝓝 c]
      fun z => dz (S.rd 0 0 f P) z * (S.rd 0 0 f P z)⁻¹ := by
    have m := @Surf.chartCoeff_mul S P (S.del 0 f) (fun Q => (f Q)⁻¹) 1 0 0 0
    simp only [add_zero] at m
    have e : (fun Q => S.del 0 f Q / f Q) = fun Q => S.del 0 f Q * (f Q)⁻¹ := by
      funext Q; rw [div_eq_mul_inv]
    rw [e]
    filter_upwards [m, @Surf.chartCoeff_del_eventuallyEq_dz S P f 0] with z hm hd
    rw [hm, Pi.mul_apply, hd]
    simp only [Surf.chartCoeff_type_zero_zero]
  filter_upwards [e1, hf.eventually_nhds, hu] with z h1 h2 h3 hz
  have hzc : z - c ≠ 0 := sub_ne_zero.2 hz
  have hloc : S.rd 0 0 f P =ᶠ[𝓝 z] fun w => (w - c) ^ D P * u w :=
    (h2.and (isOpen_ne.mem_nhds hz)).mono fun w hw => hw.1 (Or.inl hw.2)
  have hd : HasDerivAt (fun w => (w - c) ^ D P) ((D P : ℂ) * (z - c) ^ (D P - 1)) z := by
    have := (hasDerivAt_zpow (D P) (z - c) (Or.inl hzc)).comp z ((hasDerivAt_id z).sub_const c)
    simp only [mul_one] at this
    exact this
  have hud : DifferentiableAt ℝ u z := h3.1.differentiableAt (by simp)
  have hdz : dz (S.rd 0 0 f P) z = (D P : ℂ) * (z - c) ^ (D P - 1) * u z + (z - c) ^ D P * dz u z := by
    rw [wirtingerDz_congr hloc, dz_mul (hd.differentiableAt.restrictScalars ℝ) hud,
      dz_eq_deriv_of_holomorphic hd.differentiableAt, hd.deriv]
  rw [h1, hdz, hloc.self_of_nhds, zpow_sub_one₀ hzc]
  have h4 : (z - c) ^ D P ≠ 0 := zpow_ne_zero _ hzc
  have h5 := h3.2
  field_simp

private lemma weak_intble {S : Surf} {D : S.C →₀ ℤ} {f β : S.C → ℂ} (hw : S.Weak D f β)
    {b : S.C → ℂ} (hb : S.IsSmoothEverywhere 0 1 b) : S.AreaIntegrable fun P => S.del 0 f P / f P * b P := by
  apply Surf.intble_of_pole
  intro P
  obtain ⟨u, hu0, hu, hf⟩ := hw |> fun hw => weak_local hw P
  set c := S.pt P
  have hl := chartCoeff_logDeriv (hu.mono fun z hz => ⟨hz.1, hz.2.1⟩) hf
  have m := @Surf.chartCoeff_mul S P (fun Q => S.del 0 f Q / f Q) b 1 0 0 1
  simp only [add_zero, zero_add] at m
  set B := S.rd 0 1 b P
  have hB : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ B z := hb P
  have hcont : ∀ᶠ z in 𝓝 c, ContinuousAt (dz u) z ∧ ContinuousAt u z ∧ u z ≠ 0 ∧ ContinuousAt B z :=
    (hu.and hB).mono fun z hz => ⟨(contDiffAt_wirtingerDz (n := 0) (hz.1.1.of_le (by simp))).continuousAt,
      hz.1.1.continuousAt, hz.1.2.1, hz.2.continuousAt⟩
  have hc0 := hcont.self_of_nhds
  have k1 : ContinuousAt (fun z => dz u z / u z) c := hc0.1.div hc0.2.1 hc0.2.2.1
  have b1 := k1.norm.eventually_lt continuousAt_const (lt_add_one ‖dz u c / u c‖)
  have b2 := hc0.2.2.2.norm.eventually_lt continuousAt_const (lt_add_one ‖B c‖)
  have b3 : ∀ᶠ z in 𝓝 c, ‖z - c‖ < 1 := by
    filter_upwards [ball_mem_nhds c one_pos] with z hz
    simpa [dist_eq_norm] using hz
  have E : ∀ᶠ z in 𝓝 c, ∀ᶠ w in 𝓝 z, w ≠ c → S.rd 1 1 (fun P => S.del 0 f P / f P * b P) P w =
      (D P * (w - c)⁻¹ + dz u w / u w) * B w := by
    filter_upwards [(m.and hl).eventually_nhds] with z hz
    filter_upwards [hz] with w hw hwc
    rw [hw.1, Pi.mul_apply, hw.2 hwc]
  refine ⟨(|(D P : ℝ)| + (‖dz u c / u c‖ + 1)) * (‖B c‖ + 1), ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [E, b1, b2, b3, hcont] with z hE h1 h2 h3 hc hz
  have hz' : z ≠ c := hz
  have hzc : z - c ≠ 0 := sub_ne_zero.2 hz'
  have hE' : S.rd 1 1 (fun P => S.del 0 f P / f P * b P) P =ᶠ[𝓝 z]
      fun w => (D P * (w - c)⁻¹ + dz u w / u w) * B w :=
    (hE.and (isOpen_ne.mem_nhds hz')).mono fun w hw => hw.1 hw.2
  constructor
  · refine ContinuousAt.congr ?_ hE'.symm
    exact ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hzc)).add
      (hc.1.div hc.2.1 hc.2.2.1)).mul hc.2.2.2
  · rw [hE'.self_of_nhds]
    have hr : 0 < ‖z - c‖ := norm_pos_iff.2 hzc
    have h4 : ‖(D P : ℂ) * (z - c)⁻¹ + dz u z / u z‖ ≤ (|(D P : ℝ)| + (‖dz u c / u c‖ + 1)) / ‖z - c‖ := by
      calc ‖(D P : ℂ) * (z - c)⁻¹ + dz u z / u z‖
          ≤ ‖(D P : ℂ) * (z - c)⁻¹‖ + ‖dz u z / u z‖ := norm_add_le _ _
        _ ≤ |(D P : ℝ)| / ‖z - c‖ + (‖dz u c / u c‖ + 1) / ‖z - c‖ := by
          gcongr
          · rw [norm_mul, norm_inv, Complex.norm_intCast, div_eq_mul_inv]
          · exact h1.le.trans (le_div_self (by positivity) hr h3.le)
        _ = _ := by ring
    calc ‖((D P : ℂ) * (z - c)⁻¹ + dz u z / u z) * B z‖
        = ‖(D P : ℂ) * (z - c)⁻¹ + dz u z / u z‖ * ‖B z‖ := norm_mul _ _
      _ ≤ (|(D P : ℝ)| + (‖dz u c / u c‖ + 1)) / ‖z - c‖ * (‖B c‖ + 1) :=
          mul_le_mul h4 h2.le (norm_nonneg _) (by positivity)
      _ = _ := by ring

private lemma weak_isDiv {S : Surf} {D : S.C →₀ ℤ} {f : S.C → ℂ} (hw : S.Weak D f 0) :
    S.IsDiv 0 f D := by
  have key : ∀ P, MeromorphicAt (S.rd 0 0 f P) (S.pt P) ∧
      meromorphicOrderAt (S.rd 0 0 f P) (S.pt P) = D P := by
    intro P
    obtain ⟨u, hu0, hu, hf⟩ := weak_local hw P
    have han : AnalyticAt ℂ u (S.pt P) := analyticAt_of_dzBar_eq_zero (hu.mono fun z hz => by
      refine ⟨hz.1.differentiableAt (by simp), ?_⟩
      have h3 : dzBar u z / u z = 0 := by rw [← hz.2.2]; simp [Surf.rd, Surf.pull]
      exact (div_eq_zero_iff.1 h3).resolve_right hz.2.1)
    have heq : S.rd 0 0 f P =ᶠ[𝓝[≠] S.pt P] fun z => (z - S.pt P) ^ D P • u z := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      exact hf.mono fun z hz hne => by rw [smul_eq_mul]; exact hz (Or.inl hne)
    have hm : MeromorphicAt (S.rd 0 0 f P) (S.pt P) :=
      ((((MeromorphicAt.id _).sub (.const _ _)).zpow (D P)).smul han.meromorphicAt).congr heq.symm
    exact ⟨hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨u, han, hu0, heq⟩⟩
  exact ⟨fun P => (key P).1, fun P => (key P).2⟩

private lemma weak_zero {S : Surf} {f β : S.C → ℂ} (hw : S.Weak 0 f β) :
    S.IsSmoothEverywhere 0 0 f ∧ (∀ R, f R ≠ 0) ∧ β = S.delBar₂ 0 f / f := by
  have key : ∀ P, S.SmoothAt 0 0 f P ∧ f P ≠ 0 ∧ β P = S.delBar₂ 0 f P / f P := by
    intro P
    obtain ⟨u, hu0, hu, hf⟩ := weak_local hw P
    have heq : S.rd 0 0 f P =ᶠ[𝓝 (S.pt P)] u :=
      hf.mono fun z hz => by simpa using hz (Or.inr rfl)
    have hfP : f P = u (S.pt P) := by
      rw [← heq.self_of_nhds, Surf.chartCoeff_center]
    refine ⟨?_, hfP ▸ hu0, ?_⟩
    · filter_upwards [heq.eventually_nhds, hu] with z h1 h2
      exact h2.1.congr_of_eventuallyEq h1
    · rw [← Surf.chartCoeff_center 0 1 β P, hu.self_of_nhds.2.2, hfP, Surf.delBar₂, dzBar_congr heq]
  exact ⟨fun P => (key P).1, fun P => (key P).2.1, funext fun P => (key P).2.2⟩

private lemma weak_mul {S : Surf} {D D' : S.C →₀ ℤ} {f f' β β' : S.C → ℂ} (hw : S.Weak D f β)
    (hw' : S.Weak D' f' β') : ∃ h, S.Weak (D + D') h (β + β') ∧
      S.del 0 h / h =ᶠ[cofinite] S.del 0 f / f + S.del 0 f' / f' := by
  choose u hu0 hu hf using fun P => weak_local hw P
  choose u' hu0' hu' hf' using fun P => weak_local hw' P
  have hval : ∀ R, D R = 0 → f R = u R (S.pt R) := fun R hR => by
    have := (hf R).self_of_nhds (Or.inr hR)
    rwa [Surf.chartCoeff_center, hR, zpow_zero, one_mul] at this
  have hval' : ∀ R, D' R = 0 → f' R = u' R (S.pt R) := fun R hR => by
    have := (hf' R).self_of_nhds (Or.inr hR)
    rwa [Surf.chartCoeff_center, hR, zpow_zero, one_mul] at this
  set h : S.C → ℂ := fun R => u R (S.pt R) * u' R (S.pt R)
  have hnear : ∀ P, D P = 0 → D' P = 0 → h =ᶠ[𝓝 P] fun R => f R * f' R := fun P h0 h0' => by
    filter_upwards [eventually_finsupp_eq_zero_nhds D h0, eventually_finsupp_eq_zero_nhds D' h0']
      with R hR hR'
    simp only [h, hval R hR, hval' R hR']
  have hck : ∀ P, D P = 0 → S.SurfaceContDiffAt 1 0 0 f P := fun P h0 => by
    have heq : S.rd 0 0 f P =ᶠ[𝓝 (S.pt P)] u P :=
      (hf P).mono fun z hz => by simpa [h0] using hz (Or.inr h0)
    exact ((hu P).self_of_nhds.1.of_le (by simp)).congr_of_eventuallyEq heq
  have hck' : ∀ P, D' P = 0 → S.SurfaceContDiffAt 1 0 0 f' P := fun P h0 => by
    have heq : S.rd 0 0 f' P =ᶠ[𝓝 (S.pt P)] u' P :=
      (hf' P).mono fun z hz => by simpa [h0] using hz (Or.inr h0)
    exact ((hu' P).self_of_nhds.1.of_le (by simp)).congr_of_eventuallyEq heq
  refine ⟨h, ⟨fun P => (hw.1 P).add (hw'.1 P), fun P => ?_⟩, ?_⟩
  · refine ⟨fun z => u P z * u' P z, mul_ne_zero (hu0 P) (hu0' P), ?_, ?_⟩
    · filter_upwards [hu P, hu' P] with z h1 h2
      refine ⟨h1.1.mul h2.1, ?_⟩
      have e : S.rd 0 1 (β + β') P z = S.rd 0 1 β P z + S.rd 0 1 β' P z := Surf.pull_add
      rw [e, h1.2.2, h2.2.2, dzBar_mul (h1.1.differentiableAt (by simp)) (h2.1.differentiableAt (by simp))]
      have := h1.2.1
      have := h2.2.1
      field_simp
    · have hA : ∀ᶠ z in 𝓝[≠] S.pt P, D (S.loc P z) = 0 ∧ D' (S.loc P z) = 0 := by
        have := (eventually_finsupp_eq_zero D P).and (eventually_finsupp_eq_zero D' P)
        rw [← Surf.map_loc_nhdsNE P] at this
        exact this
      rw [eventually_nhdsWithin_iff] at hA
      filter_upwards [hA, hf P, hf' P] with z hA hz hz' hor
      by_cases hzc : z = S.pt P
      · rw [hzc]
        have h0 : (D + D') P = 0 := hor.resolve_left (fun h => h hzc)
        simp only [h, Surf.loc_pt, h0, sub_self, zpow_zero, one_mul]
      · obtain ⟨h1, h2⟩ := hA hzc
        have e1 := hz (Or.inl hzc)
        have e2 := hz' (Or.inl hzc)
        simp only [Surf.chartCoeff_type_zero_zero] at e1 e2
        simp only [h]
        rw [← hval _ h1, ← hval' _ h2, e1, e2, Finsupp.coe_add, Pi.add_apply,
          zpow_add₀ (sub_ne_zero.2 hzc)]
        ring
  · classical
    have hT : ∀ᶠ R in cofinite, D R = 0 ∧ D' R = 0 :=
      (D.support ∪ D'.support).eventually_cofinite_notMem.mono fun R hR => by
        simpa [not_or] using hR
    filter_upwards [hT] with P hP
    obtain ⟨h0, h0'⟩ := hP
    have hfP : f P ≠ 0 := (hval P h0) ▸ hu0 P
    have hfP' : f' P ≠ 0 := (hval' P h0') ▸ hu0' P
    have hd := Surf.del_mul (hck P h0) (hck' P h0')
    simp only [add_zero] at hd
    simp only [Pi.div_apply, Pi.add_apply]
    rw [Surf.del_congr (hnear P h0 h0'), hd, (hnear P h0 h0').self_of_nhds]
    field_simp

private lemma dzBar_inv {U : ℂ → ℂ} {c : ℂ} (hU : DifferentiableAt ℝ U c) (h0 : U c ≠ 0) :
    dzBar (fun z => (U z)⁻¹) c = -((U c) ^ 2)⁻¹ * dzBar U c := by
  have hi : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) (U c) := differentiableAt_inv h0
  have e := dzBar_comp (f := fun w : ℂ => w⁻¹) (hi.restrictScalars ℝ) hU
  rw [e, dz_eq_deriv_of_holomorphic hi, dzBar_eq_zero_of_holomorphic hi, deriv_inv]
  ring

private lemma wirtingerDz_inv_eq {U : ℂ → ℂ} {c : ℂ} (hU : DifferentiableAt ℝ U c) (h0 : U c ≠ 0) :
    dz (fun z => (U z)⁻¹) c = -((U c) ^ 2)⁻¹ * dz U c := by
  have hi : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) (U c) := differentiableAt_inv h0
  have e := wirtingerDz_comp (f := fun w : ℂ => w⁻¹) (hi.restrictScalars ℝ) hU
  rw [e, dz_eq_deriv_of_holomorphic hi, dzBar_eq_zero_of_holomorphic hi, deriv_inv]
  ring

private lemma unit_laws {S : Surf} {u : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) (h0 : ∀ R, u R ≠ 0) :
    S.Weak 0 u (S.delBar₂ 0 u / u) ∧ S.IsClosedForm (S.del 0 u / u) (S.delBar₂ 0 u / u) := by
  have ediv : ∀ a : S.C → ℂ, a / u = fun Q => (u Q)⁻¹ * a Q := fun a => funext fun Q => by
    rw [Pi.div_apply, div_eq_inv_mul]
  have hinv : ∀ P, S.SmoothAt 0 0 (fun Q => (u Q)⁻¹) P := fun P => by
    simpa using (hu P).inv (h0 P)
  have hsb : S.IsSmoothEverywhere 0 1 (S.delBar₂ 0 u / u) := fun P => by
    rw [ediv]; exact (hinv P).fun_mul (hu P).delBar_smoothAt
  have hsd : S.IsSmoothEverywhere 1 0 (S.del 0 u / u) := fun P => by
    rw [ediv]; exact (hinv P).fun_mul (hu P).del
  have rdb : ∀ P, S.rd 0 1 (S.delBar₂ 0 u / u) P =ᶠ[𝓝 (S.pt P)]
      fun z => (S.rd 0 0 u P z)⁻¹ * dzBar (S.rd 0 0 u P) z := fun P => by
    have m := @Surf.chartCoeff_mul S P (fun Q => (u Q)⁻¹) (S.delBar₂ 0 u) 0 0 0 1
    simp only [add_zero, zero_add] at m
    rw [ediv]
    filter_upwards [m, @Surf.chartCoeff_delBar S P u 0] with z hm hd
    rw [hm, Pi.mul_apply, hd]
    simp only [Surf.chartCoeff_type_zero_zero]
  have rdd : ∀ P, S.rd 1 0 (S.del 0 u / u) P =ᶠ[𝓝 (S.pt P)]
      fun z => (S.rd 0 0 u P z)⁻¹ * dz (S.rd 0 0 u P) z := fun P => by
    have m := @Surf.chartCoeff_mul S P (fun Q => (u Q)⁻¹) (S.del 0 u) 0 0 1 0
    simp only [add_zero, zero_add] at m
    rw [ediv]
    filter_upwards [m, @Surf.chartCoeff_del_eventuallyEq_dz S P u 0] with z hm hd
    rw [hm, Pi.mul_apply, hd]
    simp only [Surf.chartCoeff_type_zero_zero]
  refine ⟨⟨hsb, fun P => ⟨S.rd 0 0 u P, ?_, ?_, ?_⟩⟩, hsd, hsb, ?_⟩
  · rw [Surf.chartCoeff_center]
    exact h0 P
  · filter_upwards [hu P, rdb P] with z h1 h2
    exact ⟨h1, by rw [h2, div_eq_inv_mul]⟩
  · exact Eventually.of_forall fun z _ => by simp [Surf.chartCoeff_type_zero_zero]
  · funext P
    have hU : ContDiffAt ℝ ∞ (S.rd 0 0 u P) (S.pt P) := (hu P).self_of_nhds
    have hU0 : S.rd 0 0 u P (S.pt P) ≠ 0 := by
      rw [Surf.chartCoeff_center]
      exact h0 P
    have hd1 : DifferentiableAt ℝ (S.rd 0 0 u P) (S.pt P) := hU.differentiableAt (by simp)
    have hdi : DifferentiableAt ℝ (fun z => (S.rd 0 0 u P z)⁻¹) (S.pt P) :=
      (hU.inv hU0).differentiableAt (by simp)
    have hdz : DifferentiableAt ℝ (dz (S.rd 0 0 u P)) (S.pt P) :=
      (contDiffAt_wirtingerDz (n := 1) (hU.of_le (by simp))).differentiableAt (by simp)
    have hdzb : DifferentiableAt ℝ (dzBar (S.rd 0 0 u P)) (S.pt P) :=
      (contDiffAt_dzBar (n := 1) (hU.of_le (by simp))).differentiableAt (by simp)
    change dzBar (S.rd 1 0 (S.del 0 u / u) P) (S.pt P) = dz (S.rd 0 1 (S.delBar₂ 0 u / u) P) (S.pt P)
    rw [dzBar_congr (rdd P), wirtingerDz_congr (rdb P), dzBar_mul hdi hdz, dz_mul hdi hdzb,
      dzBar_inv hd1 hU0, wirtingerDz_inv_eq hd1 hU0, dz_dzBar_comm (hU.of_le (by simp))]
    ring

theorem Abel.weakLaws_proof [UptoEnergy] : WeakLaws := by
  intro S
  refine ⟨fun D f β hw => ⟨fun b hb => weak_intble hw hb, fun h0 => ?_, fun h0 => ?_,
    fun D' f' β' hw' => weak_mul hw hw'⟩, fun u hu h0 => unit_laws hu h0⟩
  · subst h0
    exact weak_isDiv hw
  · subst h0
    exact weak_zero hw

end AbcNumberFields.Torelli
