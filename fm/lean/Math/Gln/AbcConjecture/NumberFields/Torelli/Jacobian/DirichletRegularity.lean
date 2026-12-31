import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

namespace Abel.DirichletWeakSolution

variable {S : Surf}

private lemma indicator_chart_spec {P : S.C} {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (chartAt ℂ P).target) :
    (∀ z ∈ (chartAt ℂ P).target, (chartAt ℂ P).source.indicator (χ ∘ chartAt ℂ P) (S.loc P z) = χ z) ∧
    (∀ Q ∉ (chartAt ℂ P).source,
      (chartAt ℂ P).source.indicator (χ ∘ chartAt ℂ P) =ᶠ[𝓝 Q] fun _ => 0) ∧
    ∀ Q, S.SmoothAt 0 0 ((chartAt ℂ P).source.indicator (χ ∘ chartAt ℂ P)) Q := by
  have h1 : ∀ z ∈ (chartAt ℂ P).target,
      (chartAt ℂ P).source.indicator (χ ∘ chartAt ℂ P) (S.loc P z) = χ z := by
    intro z hz
    have hm : S.loc P z ∈ (chartAt ℂ P).source := (chartAt ℂ P).map_target hz
    rw [indicator_of_mem hm, Function.comp_apply]
    rw [show S.loc P z = (chartAt ℂ P).symm z from rfl, (chartAt ℂ P).right_inv hz]
  have hK : IsClosed (S.loc P '' tsupport χ) :=
    (hc.image_of_continuousOn ((chartAt ℂ P).continuousOn_symm.mono hs)).isClosed
  have hKs : S.loc P '' tsupport χ ⊆ (chartAt ℂ P).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chartAt ℂ P).map_target (hs hz)
  have h0 : ∀ Q ∉ S.loc P '' tsupport χ,
      (chartAt ℂ P).source.indicator (χ ∘ chartAt ℂ P) =ᶠ[𝓝 Q] fun _ => 0 := by
    intro Q hQ
    filter_upwards [hK.isOpen_compl.mem_nhds hQ] with R hR
    by_cases hR' : R ∈ (chartAt ℂ P).source
    · rw [indicator_of_mem hR', Function.comp_apply]
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      exact hR ⟨_, ht, (chartAt ℂ P).left_inv hR'⟩
    · rw [indicator_of_notMem hR']
  refine ⟨h1, fun Q hQ => h0 Q fun h => hQ (hKs h), fun Q => ?_⟩
  by_cases hQ : Q ∈ (chartAt ℂ P).source
  · have hz : chartAt ℂ P Q ∈ (chartAt ℂ P).target := (chartAt ℂ P).map_source hQ
    have e : S.loc P (chartAt ℂ P Q) = Q := (chartAt ℂ P).left_inv hQ
    rw [← e, (S.param_loc P).smoothAt_iff hz]
    filter_upwards [(chartAt ℂ P).open_target.mem_nhds hz] with v hv
    rw [S.pull_zero]
    refine hχ.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ P).open_target.mem_nhds hv] with w hw using h1 w hw
  · exact Surf.SmoothAt.zero.congr (h0 Q fun h => hQ (hKs h)).symm

private lemma contDiffOn_chartCoeff {ν : S.C → ℂ} (hν : S.IsSmoothEverywhere 1 1 ν) (P : S.C) :
    ContDiffOn ℝ ∞ (S.rd 1 1 ν P) (chartAt ℂ P).target := fun _ hz =>
  (((S.param_loc P).smoothAt_iff hz).mp (hν _)).self_of_nhds.contDiffWithinAt

private lemma integral_chart_weak {a ν : S.C → ℂ}
    (hw : ∀ u, S.IsSmoothEverywhere 0 0 u → (S.int fun P => a P * S.delBar₂ 0 u P) = -S.int fun P => ν P * u P)
    (P : S.C) (χ : ℂ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ (chartAt ℂ P).target) :
    ∫ z, S.rd 1 0 a P z * dzBar χ z = -∫ z, S.rd 1 1 ν P z * χ z := by
  obtain ⟨h1, h0, hsm⟩ := indicator_chart_spec (S := S) hχ hc hs
  have hU := S.param_loc P
  have himg : S.loc P '' (chartAt ℂ P).target = (chartAt ℂ P).source :=
    (chartAt ℂ P).symm_image_target_eq_source
  have hmeas := (chartAt ℂ P).open_target.measurableSet
  have hχ0 : ∀ z ∉ (chartAt ℂ P).target, χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hs h)
  have hd0 : ∀ z ∉ (chartAt ℂ P).target, dzBar χ z = 0 := fun z hz => by
    have : χ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hz (hs h)] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    rw [dzBar_congr this, dzBar_const]
  set u := (chartAt ℂ P).source.indicator (χ ∘ chartAt ℂ P)
  have vL : ∀ Q ∉ S.loc P '' (chartAt ℂ P).target, a Q * S.delBar₂ 0 u Q = 0 := by
    intro Q hQ
    rw [himg] at hQ
    have : S.delBar₂ 0 u Q = 0 := by
      rw [Surf.delBar_congr₂ (h0 Q hQ)]
      exact Surf.HolAt.zero.delBar_eq_zero_of_holAt
    rw [this, mul_zero]
  have vR : ∀ Q ∉ S.loc P '' (chartAt ℂ P).target, ν Q * u Q = 0 := by
    intro Q hQ
    rw [himg] at hQ
    rw [show u Q = 0 from indicator_of_notMem hQ _, mul_zero]
  have eL : (S.int fun Q => a Q * S.delBar₂ 0 u Q) = ∫ z, S.rd 1 0 a P z * dzBar χ z := by
    rw [hU.int_eq vL, ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := (chartAt ℂ P).target) (f := fun z => S.rd 1 0 a P z * dzBar χ z)
      fun z hz => by rw [hd0 z hz, mul_zero]]
    refine setIntegral_congr_fun hmeas fun z hz => ?_
    have e1 := hU.pull_delBar (a := u) (p := 0) hz
    have e2 : S.pull 0 0 u (S.loc P) =ᶠ[𝓝 z] χ := by
      rw [S.pull_zero]
      filter_upwards [(chartAt ℂ P).open_target.mem_nhds hz] with w hw using h1 w hw
    rw [dzBar_congr e2] at e1
    rw [← e1]
    simp only [Surf.pull, Surf.rd, zpow_one, zpow_zero, mul_one]
    ring
  have eR : (S.int fun Q => ν Q * u Q) = ∫ z, S.rd 1 1 ν P z * χ z := by
    rw [hU.int_eq vR, ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := (chartAt ℂ P).target) (f := fun z => S.rd 1 1 ν P z * χ z)
      fun z hz => by rw [hχ0 z hz, mul_zero]]
    refine setIntegral_congr_fun hmeas fun z hz => ?_
    simp only [Surf.pull, Surf.rd]
    rw [h1 z hz]
    ring
  rw [← eL, ← eR]
  exact hw u hsm

private lemma coeff_eq_mul_jac {a : S.C → ℂ} {F : S.C → ℂ → ℂ}
    (hFs : ∀ P, ContDiffOn ℝ ∞ (F P) (chartAt ℂ P).target)
    (hFa : ∀ P, F P =ᵐ[volume.restrict (chartAt ℂ P).target] S.rd 1 0 a P)
    (P : S.C) {z : ℂ} (hz : z ∈ (chartAt ℂ P).target) :
    F P z = F (S.loc P z) (S.pt (S.loc P z)) * S.jac (S.loc P) z := by
  set Q := S.loc P z with hQ
  set e := (chartAt ℂ P).symm.trans (chartAt ℂ Q) with he
  have hcoe : ⇑e = chartAt ℂ Q ∘ S.loc P := by
    rw [he, OpenPartialHomeomorph.coe_trans]
    rfl
  have hcoe' : ⇑e.symm = chartAt ℂ P ∘ S.loc Q := by
    rw [he, OpenPartialHomeomorph.coe_trans_symm]
    rfl
  have hsrc : e.source ⊆ (chartAt ℂ P).target := by
    rw [he, OpenPartialHomeomorph.trans_source]
    exact inter_subset_left
  have hzs : z ∈ e.source := by
    rw [he, OpenPartialHomeomorph.trans_source]
    exact ⟨hz, mem_chart_source ℂ Q⟩
  have hloc : ∀ v ∈ e.source, S.loc P v ∈ (chartAt ℂ Q).source := fun v hv => by
    rw [he, OpenPartialHomeomorph.trans_source] at hv
    exact hv.2
  have htgt : ∀ v ∈ e.source, e v ∈ (chartAt ℂ Q).target := fun v hv => by
    rw [hcoe]
    exact (chartAt ℂ Q).map_source (hloc v hv)
  have han : ∀ v ∈ e.source, AnalyticAt ℂ e v := fun v hv => by
    rw [hcoe]
    exact (S.param_loc P).analyticAt_chart_comp_param (hsrc hv) (hloc v hv)
  have hpull : ∀ v ∈ e.source, S.rd 1 0 a P v = S.rd 1 0 a Q (e v) * deriv e v := by
    intro v hv
    have h1 : S.loc P =ᶠ[𝓝 v] S.loc Q ∘ e := by
      filter_upwards [e.open_source.mem_nhds hv] with w hw
      rw [hcoe]
      exact ((chartAt ℂ Q).left_inv (hloc w hw)).symm
    have h2 := (Surf.pull_congr (a := a) (p := 1) (q := 0) h1).self_of_nhds
    have h3 := (S.param_loc Q).pull_comp (a := a) (p := 1) (q := 0)
      (han v hv).differentiableAt (htgt v hv)
    simp only [Surf.rd]
    rw [h2, h3]
    simp
  have hnull : ∀ᵐ v ∂volume.restrict e.source, F Q (e v) = S.rd 1 0 a Q (e v) := by
    rw [ae_restrict_iff' e.open_source.measurableSet]
    have hE := hFa Q
    rw [EventuallyEq, ae_restrict_iff' (chartAt ℂ Q).open_target.measurableSet, ae_iff] at hE
    have hdiff : DifferentiableOn ℝ e.symm
        ({w | ¬(w ∈ (chartAt ℂ Q).target → F Q w = S.rd 1 0 a Q w)} ∩ e.target) := by
      intro w hw
      have hw' := hw.2
      rw [he, OpenPartialHomeomorph.trans_target] at hw'
      rw [hcoe']
      exact ((S.param_loc Q).analyticAt_chart_comp_param hw'.1 hw'.2).differentiableAt.restrictScalars ℝ
        |>.differentiableWithinAt
    have himg := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
      (measure_mono_null inter_subset_left hE)
    refine ae_iff.mpr (measure_mono_null ?_ himg)
    intro v hv
    simp only [mem_ofPred_eq, Classical.not_imp] at hv
    refine ⟨e v, ⟨?_, e.map_source hv.1⟩, e.left_inv hv.1⟩
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨htgt v hv.1, hv.2⟩
  have hcont1 : ContinuousOn (F P) e.source := (hFs P).continuousOn.mono hsrc
  have hcont2 : ContinuousOn (fun v => F Q (e v) * deriv e v) e.source :=
    ((hFs Q).continuousOn.comp e.continuousOn fun v hv => htgt v hv).mul
      fun v hv => (han v hv).deriv.continuousAt.continuousWithinAt
  have hae : F P =ᵐ[volume.restrict e.source] fun v => F Q (e v) * deriv e v := by
    have h1 : F P =ᵐ[volume.restrict e.source] S.rd 1 0 a P :=
      ae_restrict_of_ae_restrict_of_subset hsrc (hFa P)
    have h2 : ∀ᵐ v ∂volume.restrict e.source, S.rd 1 0 a P v = S.rd 1 0 a Q (e v) * deriv e v :=
      (ae_restrict_iff' e.open_source.measurableSet).mpr (ae_of_all _ hpull)
    filter_upwards [h1, h2, hnull] with v h1 h2 h3
    rw [h1, h2, h3]
  rw [Measure.eqOn_open_of_ae_eq hae e.open_source hcont1 hcont2 hzs, hcoe]
  rfl

private lemma int_mul_eq_of_ae {a b : S.C → ℂ} {F : S.C → ℂ → ℂ}
    (hFa : ∀ P, F P =ᵐ[volume.restrict (chartAt ℂ P).target] S.rd 1 0 a P)
    (hrd : ∀ P, EqOn (S.rd 1 0 b P) (F P) (chartAt ℂ P).target)
    (hb : S.IsSmoothEverywhere 1 0 b) (hia : ∀ c, S.IsSmoothEverywhere 0 1 c → S.AreaIntegrable fun P => a P * c P)
    {c : S.C → ℂ} (hc : S.IsSmoothEverywhere 0 1 c) :
    (S.int fun P => b P * c P) = S.int fun P => a P * c P := by
  obtain ⟨T, χ, hχs, -, hχ1, hχt⟩ :=
    S.exists_partition (fun R => (chartAt ℂ R).source) fun R => chart_source_mem_nhds ℂ R
  have hds : ∀ R, S.IsSmoothEverywhere 0 1 fun Q => (χ R Q : ℂ) * c Q := fun R P => (hχs R P).fun_mul (hc P)
  have hsplit : ∀ g : S.C → ℂ,
      (fun P => g P * c P) = fun P => ∑ R ∈ T, g P * ((χ R P : ℂ) * c P) := by
    intro g
    funext P
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, hχ1 P, Complex.ofReal_one,
      one_mul]
  have hloc : ∀ g : S.C → ℂ, ∀ R, (S.int fun P => g P * ((χ R P : ℂ) * c P)) =
      ∫ z in (chartAt ℂ R).target,
        S.rd 1 0 g R z * S.pull 0 1 (fun Q => (χ R Q : ℂ) * c Q) (S.loc R) z := by
    intro g R
    rw [(S.param_loc R).int_eq]
    · refine setIntegral_congr_fun (chartAt ℂ R).open_target.measurableSet fun z _ => ?_
      simp only [Surf.rd, Surf.pull, zpow_one, zpow_zero, mul_one]
      ring
    · intro Q hQ
      rw [show S.loc R '' (chartAt ℂ R).target = (chartAt ℂ R).source from
        (chartAt ℂ R).symm_image_target_eq_source] at hQ
      have : χ R Q = 0 := image_eq_zero_of_notMem_tsupport fun h => hQ (hχt R h)
      simp [this]
  have hbi : ∀ R, S.AreaIntegrable fun P => b P * ((χ R P : ℂ) * c P) := fun R =>
    S.areaIntegrable_of_surfaceContDiffAt fun P => by
      have h := ((hb P).mul (hds R P)).surfaceContDiffAt_of_smoothAt 0
      rwa [add_zero, zero_add] at h
  have sb := S.int_sum T (fun R P => b P * ((χ R P : ℂ) * c P)) fun R _ => hbi R
  have sa := S.int_sum T (fun R P => a P * ((χ R P : ℂ) * c P)) fun R _ => hia _ (hds R)
  rw [hsplit b, hsplit a, sb, sa]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [hloc b R, hloc a R]
  have hE := hFa R
  rw [EventuallyEq, ae_restrict_iff' (chartAt ℂ R).open_target.measurableSet] at hE
  refine setIntegral_congr_ae (chartAt ℂ R).open_target.measurableSet ?_
  filter_upwards [hE] with z hz hzU
  rw [hrd R hzU, hz hzU]

end Abel.DirichletWeakSolution

open Abel.DirichletWeakSolution in
theorem Abel.dirichlet_proof [UptoEnergy] : Weyl → Riesz → Dirichlet := by
  intro hW hR S ν hν hint hre
  obtain ⟨a, hloc, hib, hweak, horth⟩ := hR S ν hν hint hre
  have hex : ∀ P : S.C, ∃ F : ℂ → ℂ, ContDiffOn ℝ ∞ F (chartAt ℂ P).target ∧
      F =ᵐ[volume.restrict (chartAt ℂ P).target] S.rd 1 0 a P ∧
      ∀ z ∈ (chartAt ℂ P).target, dzBar F z = S.rd 1 1 ν P z := fun P =>
    hW _ _ _ (chartAt ℂ P).open_target (hloc _ _ (S.param_loc P)) (contDiffOn_chartCoeff hν P)
      (integral_chart_weak hweak P)
  choose F hFs hFa hFd using hex
  have hrd : ∀ P, EqOn (S.rd 1 0 (fun Q => F Q (S.pt Q)) P) (F P) (chartAt ℂ P).target := by
    intro P z hz
    rw [coeff_eq_mul_jac hFs hFa P hz]
    simp only [Surf.rd, Surf.pull, zpow_one, zpow_zero, mul_one]
  have hnear : ∀ P, ∀ z ∈ (chartAt ℂ P).target,
      S.rd 1 0 (fun Q => F Q (S.pt Q)) P =ᶠ[𝓝 z] F P := fun P z hz => by
    filter_upwards [(chartAt ℂ P).open_target.mem_nhds hz] with w hw using hrd P hw
  have hsm : S.IsSmoothEverywhere 1 0 fun Q => F Q (S.pt Q) := fun P => by
    show ∀ᶠ z in 𝓝 (S.pt P), _
    filter_upwards [(chartAt ℂ P).open_target.mem_nhds (S.pt_mem P)] with z hz
    exact ((hFs P).contDiffAt ((chartAt ℂ P).open_target.mem_nhds hz)).congr_of_eventuallyEq
      (hnear P z hz)
  have hdel : S.delBar₂ 1 (fun Q => F Q (S.pt Q)) = ν := by
    funext P
    show dzBar (S.rd 1 0 (fun Q => F Q (S.pt Q)) P) (S.pt P) = ν P
    rw [dzBar_congr (hnear P _ (S.pt_mem P)), hFd P _ (S.pt_mem P), S.chartCoeff_center]
  refine ⟨fun Q => F Q (S.pt Q), hsm, hdel, fun a' b' hcl => ?_⟩
  have hK := fun (c : S.C → ℂ) (hc : S.IsSmoothEverywhere 0 1 c) => int_mul_eq_of_ae hFa hrd hsm hib hc
  have hc' : S.IsSmoothEverywhere 0 1 fun P => conj (a' P) := fun P => (hcl.1 P).conj
  have e1 : ∀ g : S.C → ℂ,
      (S.int fun P => conj (g P) * a' P) = conj (S.int fun P => g P * conj (a' P)) := by
    intro g
    rw [← S.int_conj]
    congr 1
    funext P
    simp
  rw [hK b' hcl.2.1, horth a' b' hcl, e1, e1, hK _ hc']

end AbcNumberFields.Torelli
