import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace MeromorphicSingularTensors
variable [UptoSheetSeparation]

omit [UptoSheetSeparation] in
private theorem chartCoeff_sum_apply {S : Surf} {p : ℤ} {ι : Type} (s : Finset ι) (A : ι → S.C → ℂ) (P : S.C) (z : ℂ) :
    S.rd p 0 (fun Q => ∑ i ∈ s, A i Q) P z = ∑ i ∈ s, S.rd p 0 (A i) P z := by
  simp [Surf.rd, Surf.pull, Finset.sum_mul]

omit [UptoSheetSeparation] in
private theorem polar_sum {S : Surf} {p : ℤ} {ι : Type} (s : Finset ι) (A : ι → S.C → ℂ)
    (h : ∀ i ∈ s, ∃ T m, S.Polar p (A i) T m) :
    ∃ T m, S.Polar p (fun P => ∑ i ∈ s, A i P) T m := by
  classical
  choose! T m hA using h
  refine ⟨s.biUnion T, fun P z => ∑ i ∈ s, if P ∈ T i then m i P z else 0, ?_, ?_⟩
  · intro P hP
    exact Surf.SmoothAt.sum s A fun i hi =>
      (hA i hi).1 P fun hPi => hP (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)
  · intro P _
    have loc : ∀ i ∈ s, MeromorphicAt (fun z => if P ∈ T i then m i P z else 0) (S.pt P) ∧
        ∃ u : ℂ → ℂ, (∀ᶠ z in 𝓝 (S.pt P), ContDiffAt ℝ ∞ u z) ∧
          S.rd p 0 (A i) P =ᶠ[𝓝[≠] S.pt P] fun z => (if P ∈ T i then m i P z else 0) + u z := by
      intro i hi
      by_cases hPi : P ∈ T i
      · obtain ⟨hm, u, hu, he⟩ := (hA i hi).2 P hPi
        refine ⟨by simpa [hPi] using hm, u, hu, ?_⟩
        simp only [hPi, ite_true]
        exact he
      · refine ⟨by simp [hPi, MeromorphicAt.const (0 : ℂ) (S.pt P)], S.rd p 0 (A i) P,
          (hA i hi).1 P hPi, ?_⟩
        simp [hPi]
    choose! hmer u hu he using loc
    refine ⟨MeromorphicAt.fun_sum hmer, fun z => ∑ i ∈ s, u i z, ?_, ?_⟩
    · have : ∀ᶠ z in 𝓝 (S.pt P), ∀ i ∈ s, ContDiffAt ℝ ∞ (u i) z :=
        (Filter.eventually_all_finset s).2 hu
      filter_upwards [this] with z hz
      exact ContDiffAt.sum hz
    · have : ∀ᶠ z in 𝓝[≠] S.pt P, ∀ i ∈ s,
          S.rd p 0 (A i) P z = (if P ∈ T i then m i P z else 0) + u i z :=
        (Filter.eventually_all_finset s).2 he
      filter_upwards [this] with z hz
      rw [chartCoeff_sum_apply, Finset.sum_congr rfl hz, Finset.sum_add_distrib]
      rfl

omit [UptoSheetSeparation] in
private theorem chartCoeff_sub {S : Surf} {p : ℤ} (a b : S.C → ℂ) (P : S.C) :
    S.rd p 0 (fun Q => a Q - b Q) P = S.rd p 0 a P - S.rd p 0 b P := by
  funext z
  simp [Surf.rd, Surf.pull, sub_mul]

omit [UptoSheetSeparation] in
private theorem exists_smooth_germ_sub_meromorphic {S : Surf} {p : ℤ} {a : S.C → ℂ} {T : Finset S.C} {m : S.C → ℂ → ℂ}
    (h : S.Polar p a T m) {b : S.C → ℂ} (hb : S.HasParts p b T m) {P : S.C} (hP : P ∈ T) :
    ∃ w : ℂ → ℂ, (∀ᶠ z in 𝓝 (S.pt P), ContDiffAt ℝ ∞ w z) ∧
      S.rd p 0 (fun Q => a Q - b Q) P =ᶠ[𝓝[≠] S.pt P] w := by
  obtain ⟨hmP, u, hu, hau⟩ := h.2 P hP
  have hmer : MeromorphicAt (S.rd p 0 b P - m P) (S.pt P) := (show MeromorphicAt (S.rd p 0 b P) (S.pt P) from hb.1.1 P).sub hmP
  obtain ⟨g, hg, hbg⟩ := (hmer.meromorphicOrderAt_nonneg_iff).1 (hb.2.1 P hP)
  refine ⟨u - g, ?_, ?_⟩
  · filter_upwards [hu, hg.eventually_analyticAt] with z hz hgz
    exact hz.sub (hgz.contDiffAt.restrict_scalars ℝ)
  · rw [chartCoeff_sub]
    filter_upwards [hau, hbg] with z h1 h2
    simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
    rw [h1, ← h2]
    ring

omit [UptoSheetSeparation] in
private theorem exists_smooth_delBar_eq_of_polar {S : Surf} {p : ℤ} {a : S.C → ℂ} {T : Finset S.C} {m : S.C → ℂ → ℂ}
    (h : S.Polar p a T m) {b β : S.C → ℂ} (hb : S.HasParts p b T m) (hβ : ∀ P, S.SurfaceContDiffAt 0 p 1 β P)
    (e : S.delBar₂ p a =ᶠ[cofinite] β) :
    ∃ u, (∀ P, S.SmoothAt p 0 u P) ∧ S.delBar₂ p u = β := by
  classical
  choose w hw hw' using fun P (hP : P ∈ T) => exists_smooth_germ_sub_meromorphic h hb hP
  set u : S.C → ℂ := fun Q => if hQ : Q ∈ T then w Q hQ (S.pt Q) else a Q - b Q with hu
  have hoff : ∀ Q, Q ∉ T → u =ᶠ[𝓝 Q] fun R => a R - b R := by
    intro Q hQ
    filter_upwards [(T.finite_toSet.isClosed.isOpen_compl).mem_nhds hQ] with R hR
    simp [hu, show R ∉ T from hR]
  have hne : ∀ Q, u =ᶠ[𝓝[≠] Q] fun R => a R - b R := by
    intro Q
    filter_upwards [S.nhdsNE_le_cofinite Q (T.finite_toSet.compl_mem_cofinite)] with R hR
    simp [hu, show R ∉ T from hR]
  have hsm : ∀ P, S.SmoothAt p 0 u P := by
    intro P
    by_cases hP : P ∈ T
    · have h1 : S.rd p 0 u P =ᶠ[𝓝 (S.pt P)] w P hP := by
        refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ((Surf.chartCoeff_congr_punctured (hne P)).trans (hw' P hP)) ?_
        rw [Surf.chartCoeff_center]
        simp [hu, hP]
      filter_upwards [hw P hP, h1.eventuallyEq_nhds] with z hz h2
      exact hz.congr_of_eventuallyEq h2
    · exact ((h.1 P hP).sub (hb.2.2 P hP).smoothAt).congr (hoff P hP).symm
  refine ⟨u, hsm, ?_⟩
  have hcof : S.delBar₂ p u =ᶠ[cofinite] β := by
    filter_upwards [e, T.finite_toSet.compl_mem_cofinite] with Q hQ hT
    have hT' : Q ∉ T := hT
    rw [Surf.delBar_congr₂ (hoff Q hT'), ← hQ]
    have hab : (fun R => a R - b R) = fun R => a R + (-1) * b R := by
      funext R; ring
    rw [hab, Surf.delBar_add ((h.1 Q hT').surfaceContDiffAt_of_smoothAt 1) (((hb.2.2 Q hT').smoothAt.surfaceContDiffAt_of_smoothAt 1).const_mul (-1)),
      Surf.delBar_const_mul, (hb.2.2 Q hT').delBar_eq_zero_of_holAt]
    ring
  funext P
  refine ((hsm P).delBar_smoothAt.surfaceContDiffAt_of_smoothAt 0).eq_of_frequently (hβ P) ?_
  have h3 : ∀ᶠ Q in 𝓝[≠] P, S.delBar₂ p u Q = β Q := S.nhdsNE_le_cofinite P hcof
  exact h3.frequently.filter_mono nhdsWithin_le_nhds

omit [UptoSheetSeparation] in
private theorem polar_pair [IntegrationByPartsLemmas] {S : Surf} {p : ℤ} {a : S.C → ℂ} {T : Finset S.C} {m : S.C → ℂ → ℂ}
    (h : S.Polar p a T m) {b : S.C → ℂ} (hb : ∀ P, S.HolAt (1 - p) b P) :
    S.int (fun P => b P * S.delBar₂ p a P) = -π * ∑ P ∈ T, planeResidue (m P * S.rd (1 - p) 0 b P) (S.pt P) := by
  classical
  have hc : ∀ P ∉ T, S.SurfaceContDiffAt 1 1 0 (fun Q => b Q * a Q) P := by
    intro P hP
    simpa using ((hb P).smoothAt.mul (h.1 P hP)).surfaceContDiffAt_of_smoothAt 1
  have hpole : ∀ P ∈ T, S.PoleAt 1 (fun Q => b Q * a Q) P (m P * S.rd (1 - p) 0 b P) := by
    intro P hP
    obtain ⟨hm, u, hu, he⟩ := h.2 P hP
    have hbP : AnalyticAt ℂ (S.rd (1 - p) 0 b P) (S.pt P) := hb P
    refine ⟨hm.mul hbP.meromorphicAt, fun z => S.rd (1 - p) 0 b P z * u z, ?_, ?_⟩
    · exact (hbP.contDiffAt.restrict_scalars ℝ).mul (hu.self_of_nhds.of_le (by exact_mod_cast le_top))
    · have hr := @Surf.chartCoeff_mul S P b a (1 - p) 0 p 0
      rw [sub_add_cancel, add_zero] at hr
      filter_upwards [nhdsWithin_le_nhds hr, he] with z h1 h2
      rw [h1]
      simp only [Pi.mul_apply, Pi.add_apply] at h2 ⊢
      rw [h2]
      ring
  obtain ⟨-, hint⟩ := S.stokes_poles T hc _ hpole
  rw [← hint]
  apply Surf.int_congr
  filter_upwards [T.finite_toSet.compl_mem_cofinite] with Q hQ
  have hd := Surf.delBar_mul₂ ((hb Q).smoothAt.surfaceContDiffAt_of_smoothAt 1) ((h.1 Q hQ).surfaceContDiffAt_of_smoothAt 1)
  rw [sub_add_cancel] at hd
  rw [hd, (hb Q).delBar_eq_zero_of_holAt]
  ring

omit [UptoSheetSeparation] in
private theorem polarGerm_pull {S : Surf} (p : ℤ) (P : S.C) (g : ℂ → ℂ) {u : ℂ}
    (hu : u ∈ (chartAt ℂ P).target) :
    S.pull p 0 (fun Q => g (chartAt ℂ P Q) * (S.jac (S.loc P) (chartAt ℂ P Q) ^ p)⁻¹) (S.loc P) u =
      g u := by
  have hJ : S.jac (S.loc P) u ≠ 0 := (S.param_loc P).jac_ne hu
  have hc : chartAt ℂ P (S.loc P u) = u := (chartAt ℂ P).right_inv hu
  simp only [Surf.pull, hc, zpow_zero, mul_one]
  rw [mul_assoc, inv_mul_cancel₀ (zpow_ne_zero p hJ), mul_one]

omit [UptoSheetSeparation] in
private theorem exists_polar {S : Surf} {p : ℤ} {T : Finset S.C} {m : S.C → ℂ → ℂ}
    (hm : ∀ P ∈ T, MeromorphicAt (m P) (S.pt P)) :
    ∃ a β, (∀ P ∉ T, S.SmoothAt p 0 a P) ∧
      (∀ P ∈ T, S.rd p 0 a P =ᶠ[𝓝[≠] S.pt P] m P) ∧ (∀ P, S.SmoothAt p 1 β P) ∧
      ∀ P ∉ T, S.delBar₂ p a P = β P := by
  classical
  set f : S.C → S.C → ℂ := fun P Q => m P (chartAt ℂ P Q) * (S.jac (S.loc P) (chartAt ℂ P Q) ^ p)⁻¹
  have hO : ∀ P, ∃ O : Set S.C, IsOpen O ∧ P ∈ O ∧ (P ∈ T → ∀ Q ∈ O,
      Q ∈ (chartAt ℂ P).source ∧ (Q ≠ P → AnalyticAt ℂ (m P) (chartAt ℂ P Q))) := by
    intro P
    by_cases hP : P ∈ T
    · have h1 : ∀ᶠ z in 𝓝[≠] S.pt P, AnalyticAt ℂ (m P) (chartAt ℂ P (S.loc P z)) ∧
          S.loc P z ∈ (chartAt ℂ P).source := by
        filter_upwards [(hm P hP).eventually_analyticAt,
          nhdsWithin_le_nhds ((chartAt ℂ P).open_target.mem_nhds (S.pt_mem P))] with z hz hzt
        rw [Surf.loc, (chartAt ℂ P).right_inv hzt]
        exact ⟨hz, (chartAt ℂ P).map_target hzt⟩
      have h2 : ∀ᶠ Q in 𝓝[≠] P, AnalyticAt ℂ (m P) (chartAt ℂ P Q) ∧ Q ∈ (chartAt ℂ P).source := by
        rw [← S.map_loc_nhdsNE P]; exact h1
      have h3 : ∀ᶠ Q in 𝓝 P, Q ∈ (chartAt ℂ P).source ∧
          (Q ≠ P → AnalyticAt ℂ (m P) (chartAt ℂ P Q)) := by
        filter_upwards [eventually_nhdsWithin_iff.1 h2,
          (chartAt ℂ P).open_source.mem_nhds (mem_chart_source ℂ P)] with Q hQ hs
        exact ⟨hs, fun hne => (hQ hne).1⟩
      obtain ⟨O, hOs, hOo, hPO⟩ := eventually_nhds_iff.1 h3
      exact ⟨O, hOo, hPO, fun _ Q hQ => hOs Q hQ⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h => absurd h hP⟩
  choose O hOo hPO hOT using hO
  obtain ⟨U, hU, hUd⟩ := (T : Set S.C).toFinite.t2_separation
  set O' : S.C → Set S.C := fun P => O P ∩ U P
  have hO'o : ∀ P, IsOpen (O' P) := fun P => (hOo P).inter (hU P).2
  have hPO' : ∀ P, P ∈ O' P := fun P => ⟨hPO P, (hU P).1⟩
  have hb : ∀ P, ∃ χ : S.C → ℝ, (∀ Q, S.SmoothAt 0 0 (fun R => (χ R : ℂ)) Q) ∧
      (∀ᶠ Q in 𝓝 P, χ Q = 1) ∧ tsupport χ ⊆ O' P := by
    intro P
    obtain ⟨χ, h1, -, h3, h4⟩ := S.exists_bump isClosed_singleton (hO'o P)
      (singleton_subset_iff.2 (hPO' P))
    exact ⟨χ, h1, by rwa [nhdsSet_singleton] at h3, h4⟩
  choose χ hχs hχ1 hχO using hb
  have hhol : ∀ P ∈ T, ∀ Q ∈ O' P, Q ≠ P → S.HolAt p (f P) Q := by
    intro P hP Q hQ hne
    obtain ⟨hs, han⟩ := hOT P hP Q hQ.1
    have hz : chartAt ℂ P Q ∈ (chartAt ℂ P).target := (chartAt ℂ P).map_source hs
    have hl : S.loc P (chartAt ℂ P Q) = Q := (chartAt ℂ P).left_inv hs
    have := ((S.param_loc P).holAt_iff (a := f P) (p := p) hz)
    rw [hl] at this
    refine this.2 ((han hne).congr ?_)
    filter_upwards [(chartAt ℂ P).open_target.mem_nhds hz] with u hu
    exact (polarGerm_pull p P (m P) hu).symm
  have hloc : ∀ P ∈ T, ∀ᶠ Q in 𝓝 P, (fun R => ∑ P' ∈ T, (χ P' R : ℂ) * f P' R) =ᶠ[𝓝 Q] f P := by
    intro P hP
    have h0 : ∀ P' ∈ T, P' ≠ P → ∀ᶠ Q in 𝓝 P, χ P' Q = 0 := by
      intro P' hP' hne
      have : P ∉ tsupport (χ P') := fun h => by
        have hd := hUd hP' hP hne
        exact (Set.disjoint_left.1 hd) (hχO P' h).2 (hU P).1
      exact notMem_tsupport_iff_eventuallyEq.1 this
    have h1 : ∀ᶠ Q in 𝓝 P, χ P Q = 1 ∧ ∀ P' ∈ T, P' ≠ P → χ P' Q = 0 := by
      refine (hχ1 P).and ?_
      have := (T.filter (· ≠ P)).eventually_all.2 fun P' hP' =>
        h0 P' (Finset.mem_filter.1 hP').1 (Finset.mem_filter.1 hP').2
      filter_upwards [this] with Q hQ P' hP' hne
      exact hQ P' (Finset.mem_filter.2 ⟨hP', hne⟩)
    filter_upwards [h1.eventually_nhds] with Q hQ
    filter_upwards [hQ] with R hR
    rw [Finset.sum_eq_single P (fun P' hP' hne => by simp [hR.2 P' hP' hne]) (fun h => absurd hP h)]
    simp [hR.1]
  refine ⟨fun R => ∑ P' ∈ T, (χ P' R : ℂ) * f P' R,
    fun Q => if Q ∈ T then 0 else S.delBar₂ p (fun R => ∑ P' ∈ T, (χ P' R : ℂ) * f P' R) Q,
    ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    refine Surf.SmoothAt.sum T _ fun P hP => ?_
    by_cases hs : Q ∈ tsupport (χ P)
    · have hQP : Q ≠ P := fun h => hQ (h ▸ hP)
      exact (hχs P Q).fun_mul (hhol P hP Q (hχO P hs) hQP).smoothAt
    · have e := notMem_tsupport_iff_eventuallyEq.1 hs
      refine Surf.SmoothAt.zero.congr ?_
      filter_upwards [e] with R hR
      simp [hR]
  · intro P hP
    have e1 := S.chartCoeff_congr (p := p) (q := 0) (hloc P hP).self_of_nhds
    have e2 : S.rd p 0 (f P) P =ᶠ[𝓝 (S.pt P)] m P := by
      filter_upwards [(chartAt ℂ P).open_target.mem_nhds (S.pt_mem P)] with u hu
      exact polarGerm_pull p P (m P) hu
    exact nhdsWithin_le_nhds (e1.trans e2)
  · intro Q
    by_cases hQ : Q ∈ T
    · refine Surf.SmoothAt.zero.congr ?_
      filter_upwards [hloc Q hQ, (hO'o Q).mem_nhds (hPO' Q)] with R hR hRO
      by_cases hRT : R ∈ T
      · simp [hRT]
      · have hne : R ≠ Q := fun h => hRT (h ▸ hQ)
        simp only [hRT, ite_false]
        rw [S.delBar_congr₂ hR, (hhol Q hQ R hRO hne).delBar_eq_zero_of_holAt]
    · have hsm : S.SmoothAt p 0 (fun R => ∑ P' ∈ T, (χ P' R : ℂ) * f P' R) Q := by
        refine Surf.SmoothAt.sum T _ fun P hP => ?_
        by_cases hs : Q ∈ tsupport (χ P)
        · have hQP : Q ≠ P := fun h => hQ (h ▸ hP)
          exact (hχs P Q).fun_mul (hhol P hP Q (hχO P hs) hQP).smoothAt
        · have e := notMem_tsupport_iff_eventuallyEq.1 hs
          refine Surf.SmoothAt.zero.congr ?_
          filter_upwards [e] with R hR
          simp [hR]
      refine hsm.delBar_smoothAt.congr ?_
      filter_upwards [(T.finite_toSet.isClosed.isOpen_compl).mem_nhds hQ] with R hR
      have hR' : R ∉ T := hR
      simp only [hR', ite_false]
  · intro Q hQ
    simp only [hQ, ite_false]

end MeromorphicSingularTensors

theorem polarPartLemmas_holds : PolarPartLemmasOf := fun {_} =>
  ⟨MeromorphicSingularTensors.polar_sum, MeromorphicSingularTensors.exists_smooth_delBar_eq_of_polar, MeromorphicSingularTensors.polar_pair, MeromorphicSingularTensors.exists_polar⟩

end AbcNumberFields.Torelli
