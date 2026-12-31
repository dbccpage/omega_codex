import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W}

private theorem isDiv_unique {S : Surf} {p : ℤ} {a : S.C → ℂ} {D D' : S.C →₀ ℤ} (h : S.IsDiv p a D)
    (h' : S.IsDiv p a D') : D = D' :=
  Finsupp.ext fun P => WithTop.coe_injective ((h.2 P).symm.trans (h'.2 P))

private theorem isDiv_const {S : Surf} {r : ℂ} (hr : r ≠ 0) : S.IsDiv 0 (fun _ => r) 0 := by
  have hol : ∀ P, S.HolAt 0 (fun _ => r) P := fun P => by
    unfold Surf.HolAt
    rw [Surf.chartCoeff_type_zero_zero]
    exact analyticAt_const
  refine ⟨fun P => (hol P).meromorphicAt, fun P => ?_⟩
  have h2 : ¬ 0 < S.ord 0 (fun _ => r) P := fun hlt => hr ((hol P).ord_pos_iff.mp hlt)
  simpa using le_antisymm (not_lt.mp h2) (hol P).ord_nonneg

private theorem isDiv_eq_zero_of_del [UptoEnergy] {S : Surf} {f : S.C → ℂ} {D : S.C →₀ ℤ}
    (h : S.IsDiv 0 f D) (h0 : S.del 0 f =ᶠ[cofinite] 0) : D = 0 := by
  obtain ⟨r, hr⟩ := Surf.const_of_del h.1 h0
  have h' := h.congr hr
  by_cases r0 : r = 0
  · subst r0
    obtain ⟨P⟩ := (inferInstance : Nonempty S.C)
    have hP := h'.2 P
    have : S.ord 0 (fun _ => (0 : ℂ)) P = ⊤ :=
      Surf.ord_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
    rw [this] at hP
    exact absurd hP WithTop.top_ne_coe
  · exact (isDiv_unique h' (isDiv_const r0))

private def IsFibreFamily (c : Curve Λ) (f : c.C → ℂ) (E : Multiset c.C) (Z : ℂ → Multiset c.C) :
    Prop :=
  c.Nice 0 f ∧ (∀ P, P ∉ E ↔ c.HolAt 0 f P) ∧ ∀ t, (Z t).card = E.card ∧
    c.IsDiv 0 (fun P => f P - t) (divisorOfMultiset (Z t) - divisorOfMultiset E) ∧ ∀ P, P ∈ Z t ↔ P ∉ E ∧ f P = t

omit [FiniteDimensional ℂ W] in
open Classical in
private theorem analyticOrderAt_eq_count [UptoEnergy] {c : Curve Λ} {f : c.C → ℂ}
    {E : Multiset c.C} {Z : ℂ → Multiset c.C} (h : IsFibreFamily c f E Z) {P : c.C} {z : ℂ}
    (hz : z ∈ (chartAt ℂ P).target) (hE : c.loc P z ∉ E) (t : ℂ) :
    analyticOrderAt (fun u => f (c.loc P u) - t) z = ((Z t).count (c.loc P z) : ℕ) := by
  have hψ := Surf.param_loc (S := c.toSurf) P
  have han : AnalyticAt ℂ (fun u => f (c.loc P u)) z := by
    have := (hψ.holAt_iff (a := f) (p := 0) hz).1 ((h.2.1 _).1 hE)
    simpa [Surf.pull_zero] using this
  have han' : AnalyticAt ℂ (fun u => f (c.loc P u) - t) z := han.sub analyticAt_const
  have hord := hψ.ord_eq (a := fun Q => f Q - t) (p := 0) hz
  rw [Surf.pull_zero, (h.2.2 t).2.1.2 (c.loc P z), han'.meromorphicOrderAt_eq] at hord
  have hc : (divisorOfMultiset (Z t) - divisorOfMultiset E) (c.loc P z) = ((Z t).count (c.loc P z) : ℤ) := by
    rw [Finsupp.sub_apply, multisetDivisor_apply, multisetDivisor_apply, Multiset.count_eq_zero.mpr hE]
    simp
  rw [hc] at hord
  cases hk : analyticOrderAt (fun u => f (c.loc P u) - t) z with
  | top => rw [hk] at hord; simp at hord
  | coe k =>
    rw [hk] at hord
    simp only [ENat.map_natCast] at hord
    have : (k : ℤ) = (Z t).count (c.loc P z) := by exact_mod_cast hord.symm
    exact_mod_cast this

open Classical in
private theorem exists_local_roots [UptoEnergy] [DiscreteTopology Λ] {c : Curve Λ} {f : c.C → ℂ}
    {E : Multiset c.C} {Z : ℂ → Multiset c.C} (h : IsFibreFamily c f E Z) {t₀ : ℂ} {P : c.C}
    (hP : P ∈ Z t₀) {O : Set c.C} (hO : O ∈ 𝓝 P) :
    ∃ r > 0, ∃ A : ℂ → Multiset ℂ,
      (∀ z ∈ closedBall (c.pt P) r, z ∈ (chartAt ℂ P).target ∧ c.loc P z ∈ O ∧
        c.lf P z - c.x (c.loc P z) ∈ Λ) ∧
      (∀ᶠ t in 𝓝 t₀, (A t).card = (Z t₀).count P ∧ (∀ z ∈ A t, z ∈ ball (c.pt P) r) ∧
        ∀ z ∈ closedBall (c.pt P) r,
          analyticOrderAt (fun u => f (c.loc P u) - t) z = ((A t).count z : ℕ)) ∧
      ∀ w : W,
        AnalyticAt ℂ (fun t => ((A t).map fun z => ⟪w, c.lf P z⟫_ℂ).sum) t₀ ∧
        deriv (fun t => ((A t).map fun z => ⟪w, c.lf P z⟫_ℂ).sum) t₀ =
          -planeResidue (fun z => -1 / (f (c.loc P z) - t₀) * deriv (fun u => ⟪w, c.lf P u⟫_ℂ) z)
            (c.pt P) := by
  obtain ⟨hPE, hft⟩ := ((h.2.2 t₀).2.2 P).1 hP
  have hp : c.pt P ∈ (chartAt ℂ P).target := mem_chart_target ℂ P
  have hlp : c.loc P (c.pt P) = P := Surf.loc_pt (S := c.toSurf) P
  have han0 : AnalyticAt ℂ (fun u => f (c.loc P u)) (c.pt P) := by
    have := (h.2.1 P).1 hPE
    simpa [Surf.HolAt, Surf.chartCoeff_type_zero_zero] using this
  set F : ℂ × ℂ → ℂ := fun q => f (c.loc P q.1) - q.2 with hFdef
  have hF : AnalyticAt ℂ F (c.pt P, t₀) := by
    have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => f (c.loc P q.1)) (c.pt P, t₀) := AnalyticAt.comp (g := fun u => f (c.loc P u)) (f := Prod.fst) (x := (c.pt P, t₀)) han0 analyticAt_fst
    exact h1.sub analyticAt_snd
  have hm : analyticOrderAt (fun z => F (z, t₀)) (c.pt P) = ((Z t₀).count P : ℕ) := by
    have := analyticOrderAt_eq_count h hp (by rwa [hlp]) t₀
    rwa [hlp] at this
  have hU : (chartAt ℂ P).target ∩ {z | c.loc P z ∈ O ∧ c.lf P z - c.x (c.loc P z) ∈ Λ ∧
      AnalyticAt ℂ (c.lf P) z} ∈ 𝓝 (c.pt P) := by
    refine inter_mem ((chartAt ℂ P).open_target.mem_nhds hp) ?_
    have hO' : O ∈ map (c.loc P) (𝓝 (c.pt P)) := by
      rw [Surf.map_loc_nhds (S := c.toSurf) P]; exact hO
    filter_upwards [Filter.mem_map.1 hO', c.curve_localLift_near P, (c.an P).eventually_analyticAt] with z h1 h2 h3
    exact ⟨h1, h2.1, h3⟩
  obtain ⟨r, hr0, ⟨A, -, hAev, hAg⟩, hrU⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    ((disc_sum hF hm).and (nhdsWithin_le_nhds (eventually_closedBall_subset hU)))).exists
  refine ⟨r, hr0, A, fun z hz => ⟨(hrU hz).1, (hrU hz).2.1, (hrU hz).2.2.1⟩, ?_, fun w => ?_⟩
  · filter_upwards [hAev] with t ht
    exact ⟨ht.1, ht.2.1, fun z hz => ht.2.2 z hz⟩
  have hg : AnalyticOnNhd ℂ (fun z => ⟪w, c.lf P z⟫_ℂ) (closedBall (c.pt P) r) := fun z hz =>
    ((innerSL ℂ w).analyticAt _).comp (hrU hz).2.2.2
  obtain ⟨han, hder⟩ := hAg _ hg
  refine ⟨han, ?_⟩
  show (fderiv ℂ _ t₀) 1 = _
  rw [hder 1]
  congr 1
  apply planeResidue_congr
  refine nhdsWithin_le_nhds ?_
  filter_upwards [han0.eventually_analyticAt] with z hz
  have hd : HasFDerivAt F ((fderiv ℂ (fun u => f (c.loc P u)) z).comp
      (ContinuousLinearMap.fst ℂ ℂ ℂ) - ContinuousLinearMap.snd ℂ ℂ ℂ) (z, t₀) := by
    have h1 := HasFDerivAt.comp (g := fun u => f (c.loc P u)) (f := Prod.fst) (z, t₀)
      hz.differentiableAt.hasFDerivAt (hasFDerivAt_fst (p := (z, t₀)))
    exact h1.sub (hasFDerivAt_snd (p := (z, t₀)))
  rw [hd.fderiv]
  simp [hFdef]

open Classical in
private theorem fibre_track [UptoEnergy] [DiscreteTopology Λ] {c : Curve Λ} {f : c.C → ℂ}
    {E : Multiset c.C} {Z : ℂ → Multiset c.C} (h : IsFibreFamily c f E Z) (t₀ : ℂ) :
    ∃ A : c.C → ℂ → Multiset ℂ,
      (∀ᶠ t in 𝓝 t₀, c.sum (Z t) - ∑ P ∈ (Z t₀).toFinset, ((A P t).map (c.lf P)).sum ∈ Λ) ∧
      ∀ P ∈ (Z t₀).toFinset, ∀ w : W,
        AnalyticAt ℂ (fun t => ((A P t).map fun z => ⟪w, c.lf P z⟫_ℂ).sum) t₀ ∧
        deriv (fun t => ((A P t).map fun z => ⟪w, c.lf P z⟫_ℂ).sum) t₀ =
          -planeResidue (fun z => -1 / (f (c.loc P z) - t₀) * deriv (fun u => ⟪w, c.lf P u⟫_ℂ) z)
            (c.pt P) := by
  classical
  have hmemT : ∀ P ∈ (Z t₀).toFinset, P ∈ Z t₀ := fun P hP => Multiset.mem_toFinset.1 hP
  obtain ⟨U, hU, hdisj⟩ := (Z t₀).toFinset.finite_toSet.t2_separation
  have hO : ∀ P ∈ (Z t₀).toFinset, U P \ ↑E.toFinset ∈ 𝓝 P := by
    intro P hP
    have hPE := (((h.2.2 t₀).2.2 P).1 (hmemT P hP)).1
    exact ((hU P).2.sdiff E.toFinset.finite_toSet.isClosed).mem_nhds
      ⟨(hU P).1, fun hm => hPE (by simpa using hm)⟩
  choose! r hr A hA hev hder using fun P (hP : P ∈ (Z t₀).toFinset) =>
    exists_local_roots h (hmemT P hP) (hO P hP)
  refine ⟨A, ?_, fun P hP w => hder P hP w⟩
  filter_upwards [(Filter.eventually_all_finset (Z t₀).toFinset).2 hev] with t ht
  have hmem : ∀ P ∈ (Z t₀).toFinset, ∀ z ∈ A P t, z ∈ closedBall (c.pt P) (r P) :=
    fun P hP z hz => ball_subset_closedBall ((ht P hP).2.1 z hz)
  have hle : ∑ P ∈ (Z t₀).toFinset, (A P t).map (c.loc P) ≤ Z t := by
    rw [Multiset.le_iff_count]
    intro Q
    rw [Multiset.count_sum']
    by_cases hQ : ∃ P ∈ (Z t₀).toFinset, ∃ z ∈ A P t, c.loc P z = Q
    · obtain ⟨P, hP, z, hz, rfl⟩ := hQ
      obtain ⟨hzt, hzO, -⟩ := hA P hP z (hmem P hP z hz)
      rw [Finset.sum_eq_single P]
      · have e1 : ((A P t).map (c.loc P)).count (c.loc P z) = (A P t).count z := by
          rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
          congr 1
          apply Multiset.filter_congr
          intro a ha
          have hat := (hA P hP a (hmem P hP a ha)).1
          have hinj : InjOn (chartAt ℂ P).symm (chartAt ℂ P).target := by
            simpa using (chartAt ℂ P).symm.injOn
          exact ⟨fun e => hinj hzt hat e, fun e => by rw [e]⟩
        have e2 := analyticOrderAt_eq_count h hzt (fun hm => hzO.2 (by simpa using hm)) t
        rw [(ht P hP).2.2 z (hmem P hP z hz)] at e2
        rw [e1]
        exact le_of_eq (by exact_mod_cast e2)
      · intro P' hP' hne
        rw [Multiset.count_eq_zero]
        intro hm
        obtain ⟨z', hz', e⟩ := Multiset.mem_map.1 hm
        have h1 := (hA P' hP' z' (hmem P' hP' z' hz')).2.1.1
        rw [e] at h1
        exact Set.disjoint_left.1 (hdisj (Finset.mem_coe.2 hP') (Finset.mem_coe.2 hP) hne) h1 hzO.1
      · intro hP'
        exact absurd hP hP'
    · push Not at hQ
      rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      intro P hP
      rw [Multiset.count_eq_zero]
      intro hm
      obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 hm
      exact hQ P hP z hz e
  have hcard : (Z t).card ≤ (∑ P ∈ (Z t₀).toFinset, (A P t).map (c.loc P)).card := by
    rw [Multiset.card_sum]
    simp only [Multiset.card_map]
    rw [Finset.sum_congr rfl (fun P hP => (ht P hP).1), Multiset.toFinset_sum_count_eq,
      (h.2.2 t).1, (h.2.2 t₀).1]
  rw [← Multiset.eq_of_le_of_card_le hle hcard]
  have hsum : ∀ N : Multiset c.C, c.sum N = Multiset.sumAddMonoidHom (Multiset.mapAddMonoidHom c.x N) :=
    fun N => rfl
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun P hP => ?_
  simp only [Multiset.mapAddMonoidHom_apply, Multiset.map_map, Function.comp_def]
  change ((A P t).map (fun x => c.x (c.loc P x))).sum - _ ∈ Λ
  rw [← Multiset.sum_map_sub]
  refine multiset_sum_mem _ fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
  rw [← neg_sub]
  exact Λ.neg_mem (hA P hP z (hmem P hP z hz)).2.2

open Classical in
private theorem sum_residue_fibre_eq_zero [UptoEnergy] [DiscreteTopology Λ] {c : Curve Λ} {f : c.C → ℂ}
    {E : Multiset c.C} {Z : ℂ → Multiset c.C} (h : IsFibreFamily c f E Z) (t₀ : ℂ) (w : W) :
    ∑ P ∈ (Z t₀).toFinset,
      planeResidue (fun z => -1 / (f (c.loc P z) - t₀) * deriv (fun u => ⟪w, c.lf P u⟫_ℂ) z) (c.pt P) = 0 := by
  set T := (Z t₀).toFinset
  set a : c.C → ℂ := fun Q => -1 * ((f Q - t₀)⁻¹ * c.form w Q) with ha_def
  have hrd : ∀ P, c.rd 1 0 a P = fun z => (-1 * (f (c.loc P z) - t₀)⁻¹) * c.rd 1 0 (c.form w) P z := by
    intro P
    funext z
    simp only [Surf.rd, Surf.pull, ha_def]
    ring
  have hfloc : ∀ P, MeromorphicAt (fun z => f (c.loc P z)) (c.pt P) := by
    intro P
    have := h.1.1 P
    unfold Surf.IsMeromorphicTensorAt at this
    rwa [Surf.chartCoeff_type_zero_zero] at this
  have hMer : c.IsMeromorphicTensor 1 a := by
    intro P
    unfold Surf.IsMeromorphicTensorAt
    rw [hrd P]
    exact (MeromorphicAt.const (-1) _).mul (((hfloc P).sub (MeromorphicAt.const t₀ _)).inv)
      |>.mul (c.form_hol w P).meromorphicAt
  have hdiv := (h.2.2 t₀).2.1
  have hinv := hdiv.inv
  rw [neg_zero] at hinv
  have hT : ∀ P ∉ T, 0 ≤ c.ord 1 a P := by
    intro P hP
    have hPZ : P ∉ Z t₀ := by simpa [T] using hP
    have e1 : c.ord 1 a P = c.ord 1 (fun Q => (f Q - t₀)⁻¹ * c.form w Q) P :=
      Surf.ord_const_mul (by norm_num)
    have e2 := Surf.ord_mul (p := 0) (p' := 1) (hinv.1 P) ((c.form_hol w P).meromorphicAt)
    rw [zero_add] at e2
    rw [e1, e2, hinv.2 P]
    refine add_nonneg ?_ (c.form_hol w P).ord_nonneg
    have hc : (Z t₀).count P = 0 := Multiset.count_eq_zero.mpr hPZ
    simp only [Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_sub, Pi.sub_apply, multisetDivisor_apply]
    simp [hc]
  have hsum := Surf.sum_res (S := c.toSurf) hMer T hT
  rw [← hsum]
  refine Finset.sum_congr rfl fun P _ => ?_
  unfold Surf.res
  apply planeResidue_congr
  apply Filter.EventuallyEq.filter_mono _ nhdsWithin_le_nhds
  rw [hrd P]
  filter_upwards [c.curve_chartCoeff_form w P, (c.an P).eventually_analyticAt] with z hz hzan
  have hd : HasDerivAt (fun u => ⟪w, c.lf P u⟫_ℂ) ⟪w, deriv (c.lf P) z⟫_ℂ z := by
    have := (innerSL ℂ w).hasFDerivAt.comp_hasDerivAt z hzan.differentiableAt.hasDerivAt
    exact this
  rw [hd.deriv, hz]
  ring

open Classical in
private theorem fibre_sum_local [UptoEnergy] [DiscreteTopology Λ] {c : Curve Λ} {f : c.C → ℂ}
    {E : Multiset c.C} {Z : ℂ → Multiset c.C} (h : IsFibreFamily c f E Z) (t₀ : ℂ) :
    ∃ G : ℂ → W, AnalyticAt ℂ G t₀ ∧ deriv G t₀ = 0 ∧ ∀ᶠ t in 𝓝 t₀, c.sum (Z t) - G t ∈ Λ := by
  obtain ⟨A, hA, hAd⟩ := fibre_track h t₀
  set G : ℂ → W := fun t => ∑ P ∈ (Z t₀).toFinset, ((A P t).map (c.lf P)).sum with hG_def
  have hinner : ∀ w : W, (fun t => ⟪w, G t⟫_ℂ) =
      fun t => ∑ P ∈ (Z t₀).toFinset, ((A P t).map fun z => ⟪w, c.lf P z⟫_ℂ).sum := by
    intro w
    funext t
    simp only [hG_def, inner_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    exact (map_multiset_sum (innerSL ℂ w) _).trans (by rw [Multiset.map_map]; rfl)
  have hc : ∀ w : W, AnalyticAt ℂ (fun t => ⟪w, G t⟫_ℂ) t₀ := by
    intro w
    rw [hinner w]
    have := Finset.analyticAt_sum (𝕜 := ℂ) (Z t₀).toFinset (fun P hP => (hAd P hP w).1)
    simpa [Finset.sum_fn] using this
  have hGan : AnalyticAt ℂ G t₀ := by
    let b := stdOrthonormalBasis ℂ W
    have e : G = fun t => ∑ i, ⟪b i, G t⟫_ℂ • b i := funext fun t => (b.sum_repr' (G t)).symm
    rw [e]
    have := Finset.analyticAt_sum (𝕜 := ℂ) (Finset.univ : Finset (Fin (Module.finrank ℂ W)))
      (fun i _ => (hc (b i)).smul (analyticAt_const (v := b i)))
    simpa [Finset.sum_fn] using this
  refine ⟨G, hGan, ?_, hA⟩
  apply ext_inner_left ℂ
  intro w
  have hd := ((innerSL ℂ w).hasFDerivAt.comp_hasDerivAt t₀ hGan.differentiableAt.hasDerivAt).deriv
  have e : deriv (fun t => ⟪w, G t⟫_ℂ) t₀ = ⟪w, deriv G t₀⟫_ℂ := by simpa [Function.comp_def] using hd
  rw [← e, hinner w, deriv_fun_sum (fun P hP => (hAd P hP w).1.differentiableAt)]
  rw [Finset.sum_congr rfl fun P hP => (hAd P hP w).2, Finset.sum_neg_distrib, sum_residue_fibre_eq_zero h t₀ w]
  simp

omit [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private theorem eventually_eq_of_mem_discrete [DiscreteTopology Λ] {g : ℂ → W} {t : ℂ}
    (hg : ContinuousAt g t) (hΛ : ∀ᶠ s in 𝓝 t, g s ∈ Λ) : ∀ᶠ s in 𝓝 t, g s = g t := by
  obtain ⟨V, hVo, hVe⟩ := isOpen_induced_iff.mp (isOpen_discrete ({0} : Set Λ))
  have h0V : (0 : W) ∈ V := by
    have : (0 : Λ) ∈ Subtype.val ⁻¹' V := by rw [hVe]; rfl
    simpa using this
  have ht : Tendsto (fun s => g s - g t) (𝓝 t) (𝓝 0) := by
    have : Tendsto (fun s => g s - g t) (𝓝 t) (𝓝 (g t - g t)) :=
      hg.tendsto.sub tendsto_const_nhds
    rwa [sub_self] at this
  filter_upwards [ht.eventually (hVo.mem_nhds h0V), hΛ] with s hs hsΛ
  have hmem : (⟨g s - g t, Λ.sub_mem hsΛ hΛ.self_of_nhds⟩ : Λ) ∈ Subtype.val ⁻¹' V := hs
  rw [hVe, Set.mem_singleton_iff] at hmem
  have := congrArg Subtype.val hmem
  exact sub_eq_zero.mp (by simpa using this)

private theorem fibre_sum_sub_mem [UptoEnergy] [DiscreteTopology Λ] {c : Curve Λ} {f : c.C → ℂ}
    {E : Multiset c.C} {Z : ℂ → Multiset c.C} (h : IsFibreFamily c f E Z) (t : ℂ) :
    c.sum (Z t) - c.sum (Z 0) ∈ Λ := by
  have hloc : IsLocallyConstant fun t => (c.sum (Z t) : W ⧸ Λ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨G, hG, -, hGZ⟩ := fibre_sum_local h t₀
    have hd : ∀ᶠ t in 𝓝 t₀, deriv G t = 0 := by
      filter_upwards [hGZ.eventually_nhds, hG.eventually_analyticAt] with t ht htG
      obtain ⟨G', hG', hG'0, hG'Z⟩ := fibre_sum_local h t
      have key : ∀ᶠ s in 𝓝 t, G s - G' s = G t - G' t := by
        refine eventually_eq_of_mem_discrete (Λ := Λ) (htG.continuousAt.sub hG'.continuousAt) ?_
        filter_upwards [ht, hG'Z] with s h1 h2
        convert Λ.sub_mem h2 h1 using 1
        abel
      have hGe : G =ᶠ[𝓝 t] fun s => G' s + (G t - G' t) :=
        key.mono fun s hs => by simp only [← hs, add_sub_cancel]
      rw [hGe.deriv_eq, deriv_add_const, hG'0]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and (hG.eventually_analyticAt.and hGZ))
    filter_upwards [ball_mem_nhds t₀ hε] with t ht
    have hconst : G t = G t₀ :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun s hs => (hball s hs).2.1.differentiableAt.differentiableWithinAt)
        (fun s hs => (hball s hs).1) ht (mem_ball_self hε)
    rw [QuotientAddGroup.eq]
    have h1 := (hball t ht).2.2
    have h2 := (hball t₀ (mem_ball_self hε)).2.2
    rw [hconst] at h1
    convert Λ.sub_mem h2 h1 using 1
    abel
  have := hloc.apply_eq_of_preconnectedSpace t 0
  rw [QuotientAddGroup.eq] at this
  convert Λ.neg_mem this using 1
  abel

private theorem sum_zeros_sub_sum_poles [UptoEnergy] [DiscreteTopology Λ] {c : Curve Λ}
    {f : c.C → ℂ} {E : Multiset c.C} {Z : ℂ → Multiset c.C} (h : IsFibreFamily c f E Z) :
    c.sum (Z 0) - c.sum E ∈ Λ := by
  obtain ⟨hf, hE, hZ⟩ := h
  have hsum : ∀ A B : Multiset c.C, c.sum (A + B) = c.sum A + c.sum B := fun A B => by
    simp [Curve.sum]
  have hfD : c.IsDiv 0 f (divisorOfMultiset (Z 0) - divisorOfMultiset E) := by simpa using (hZ 0).2.1
  have hinv : c.IsDiv 0 (fun Q => (f Q)⁻¹) (divisorOfMultiset E - divisorOfMultiset (Z 0)) := by
    have := hfD.inv
    rwa [neg_zero, neg_sub] at this
  obtain ⟨y, hy, hyf, -⟩ := hinv.1.exists_nice
  have hyD : c.IsDiv 0 y (divisorOfMultiset E - divisorOfMultiset (Z 0)) := hinv.congr hyf.symm
  by_cases h0 : c.del 0 y =ᶠ[cofinite] 0
  · have h1 := isDiv_eq_zero_of_del hyD h0
    rw [sub_eq_zero] at h1
    rw [multisetDivisor_injective h1, sub_self]
    exact Λ.zero_mem
  obtain ⟨E', -, hE', hZ'⟩ := Surf.fibres hy h0
  choose Z' hZ' using hZ'
  have hF' : IsFibreFamily c y E' Z' := ⟨hy, hE', fun t => ⟨(hZ' t).1, (hZ' t).2.1, (hZ' t).2.2.1⟩⟩
  have hy0 : divisorOfMultiset (Z' 0) - divisorOfMultiset E' = divisorOfMultiset E - divisorOfMultiset (Z 0) :=
    isDiv_unique (by simpa using (hZ' 0).2.1) hyD
  have hshift : ∀ s : ℂ, s ≠ 0 → c.sum (Z' s) + c.sum E = c.sum (Z s⁻¹) + c.sum (Z' 0) := by
    intro s hs
    have hprod := (hZ s⁻¹).2.1.mul ((isDiv_const (S := c.toSurf) (neg_ne_zero.mpr hs)).mul hfD.inv)
    rw [show (0 : ℤ) + (0 + -0) = 0 by simp] at hprod
    have heq : (fun Q => (f Q - s⁻¹) * ((-s) * (f Q)⁻¹)) =ᶠ[cofinite] fun Q => y Q - s := by
      filter_upwards [hyf, hfD.eventually_ne] with Q hQ hQ0
      rw [hQ]
      field_simp
      ring
    have h1 := isDiv_unique (hprod.congr heq) (hZ' s).2.1
    rw [zero_add] at h1
    have h2 : divisorOfMultiset (Z' s + E) = divisorOfMultiset (Z s⁻¹ + Z' 0) := by
      rw [multisetDivisor_add, multisetDivisor_add]
      rw [eq_sub_iff_add_eq] at h1
      rw [sub_eq_iff_eq_add] at hy0
      rw [← h1, hy0]
      abel
    rw [← hsum, ← hsum, multisetDivisor_injective h2]
  obtain ⟨G, hG, -, hGZ⟩ := fibre_sum_local hF' 0
  have hK : G 0 - (c.sum (Z 0) + c.sum (Z' 0) - c.sum E) ∈ Λ := by
    have ht : Tendsto (fun s => G s - (c.sum (Z 0) + c.sum (Z' 0) - c.sum E)) (𝓝[≠] (0 : ℂ))
        (𝓝 (G 0 - (c.sum (Z 0) + c.sum (Z' 0) - c.sum E))) :=
      (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    refine (AddSubgroup.isClosed_of_discreteTopology (U := Λ)).mem_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds hGZ, self_mem_nhdsWithin] with s h1 (hs : s ≠ 0)
    have h2 := fibre_sum_sub_mem ⟨hf, hE, hZ⟩ s⁻¹
    have h3 := hshift s hs
    have e : G s - (c.sum (Z 0) + c.sum (Z' 0) - c.sum E) =
        (c.sum (Z s⁻¹) - c.sum (Z 0)) - (c.sum (Z' s) - G s) := by
      rw [show c.sum (Z s⁻¹) = c.sum (Z' s) + c.sum E - c.sum (Z' 0) by rw [h3]; abel]
      abel
    show G s - _ ∈ Λ
    rw [e]
    exact Λ.sub_mem h2 h1
  have h0' := hGZ.self_of_nhds
  convert Λ.sub_mem (Λ.neg_mem hK) h0' using 1
  abel

theorem Abel.abelSum_proof [UptoEnergy] : AbelSum := by
  intro W _ _ _ Λ _ c a D hD
  obtain ⟨b, hb, hba, -⟩ := hD.1.exists_nice
  have hbD : c.IsDiv 0 b D := hD.congr hba.symm
  by_cases h0 : c.del 0 b =ᶠ[cofinite] 0
  · rw [isDiv_eq_zero_of_del hbD h0]
    simp [Curve.aj]
  obtain ⟨E, -, hE, hZ⟩ := Surf.fibres hb h0
  choose Z hZ using hZ
  have hF : IsFibreFamily c b E Z := ⟨hb, hE, fun t => ⟨(hZ t).1, (hZ t).2.1, (hZ t).2.2.1⟩⟩
  have hD0 : D = divisorOfMultiset (Z 0) - divisorOfMultiset E := by
    have h1 := (hZ 0).2.1
    simp only [sub_zero] at h1
    exact isDiv_unique hbD h1
  have hneg : c.aj (-divisorOfMultiset E) = -c.sum E := by
    have := c.curve_abelJacobi_add (divisorOfMultiset E) (-divisorOfMultiset E)
    rw [add_neg_cancel, c.curve_abelJacobi_divisorOfMultiset] at this
    have h00 : c.aj 0 = 0 := by simp [Curve.aj]
    rw [h00] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  rw [hD0, sub_eq_add_neg, c.curve_abelJacobi_add, c.curve_abelJacobi_divisorOfMultiset, hneg, ← sub_eq_add_neg]
  exact sum_zeros_sub_sum_poles hF

end AbcNumberFields.Torelli
