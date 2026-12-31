import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli.CoordinateFunctionSheets
open Set Filter Metric Topology Polynomial

private lemma ord_nonneg_of_holAt {S : Surf} {p : ℤ} {a : S.C → ℂ} {P : S.C} (h : S.HolAt p a P) :
    0 ≤ S.ord p a P :=
  AnalyticAt.meromorphicOrderAt_nonneg h

private lemma ord_eq_zero_iff {S : Surf} {p : ℤ} {a : S.C → ℂ} {P : S.C} (h : S.HolAt p a P) :
    S.ord p a P = 0 ↔ a P ≠ 0 := by
  have := (AnalyticAt.meromorphicNFAt h).meromorphicOrderAt_eq_zero_iff
  rwa [Surf.chartCoeff_center] at this

private lemma zeros_finite {S : Surf} {x : S.C → ℂ} {D : S.C →₀ ℤ} (hd : S.IsDiv 0 x D) :
    {P | S.HolAt 0 x P ∧ x P = 0}.Finite := by
  refine D.support.finite_toSet.subset fun P hP => ?_
  have h0 : S.ord 0 x P ≠ 0 := fun h => (ord_eq_zero_iff hP.1).mp h hP.2
  rw [hd.2 P] at h0
  simpa using h0

private lemma del_ne_zero {S : Surf} {x : S.C → ℂ} {D : S.C →₀ ℤ} (hd : S.IsDiv 0 x D)
    (h1 : ∀ P, D P ≤ 1) {P : S.C} (hh : S.HolAt 0 x P) (h0 : x P = 0) : S.del 0 x P ≠ 0 := by
  have hne : S.ord 0 x P ≠ 0 := fun h => (ord_eq_zero_iff hh).mp h h0
  have hnn := ord_nonneg_of_holAt hh
  rw [hd.2 P] at hne hnn
  have hD : D P = 1 := by
    have a : D P ≠ 0 := by simpa using hne
    have b : 0 ≤ D P := by exact_mod_cast hnn
    have := h1 P
    omega
  have hdel := S.ord_del (hd.1 P) (m := 1) (by rw [hd.2 P, hD]) one_ne_zero
  refine (ord_eq_zero_iff hh.del).mp ?_
  rw [hdel]
  rfl

private lemma exists_le_norm {S : Surf} {x : S.C → ℂ} (hn : S.Nice 0 x) {V : Set S.C} (hV : IsOpen V)
    (hz : ∀ P, S.HolAt 0 x P → x P = 0 → P ∈ V) : ∃ ε > 0, ∀ P ∉ V, S.HolAt 0 x P → ε ≤ ‖x P‖ := by
  classical
  have loc : ∀ P ∈ Vᶜ, ∃ ε > 0, ∀ᶠ R in 𝓝 P, S.HolAt 0 x R → ε ≤ ‖x R‖ := by
    intro P hP
    rcases le_or_gt 0 (S.ord 0 x P) with hle | hlt
    · have hh := hn.2 P hle
      have hx : x P ≠ 0 := fun h => hP (hz P hh h)
      have hc : ContinuousAt x P := (hh.smoothAt.surfaceContDiffAt_of_smoothAt 0).continuousAt
      refine ⟨‖x P‖ / 2, by positivity, ?_⟩
      have := (continuous_norm.continuousAt.comp hc).eventually
        (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hx)))
      exact this.mono fun R hR _ => hR.le
    · refine ⟨1, one_pos, ?_⟩
      have ht : Tendsto (fun u => x (S.loc P u)) (𝓝[≠] S.pt P) (Bornology.cobounded ℂ) := by
        have := tendsto_cobounded_of_meromorphicOrderAt_neg hlt
        simpa [Surf.chartCoeff_type_zero_zero] using this
      have ht' : Tendsto x (𝓝[≠] P) (Bornology.cobounded ℂ) := by
        rw [← S.map_loc_nhdsNE P]
        exact ht
      have hev : ∀ᶠ R in 𝓝[≠] P, 1 ≤ ‖x R‖ :=
        (tendsto_norm_cobounded_atTop.comp ht').eventually (eventually_ge_atTop 1)
      rw [eventually_nhdsWithin_iff] at hev
      refine hev.mono fun R hR hhol => ?_
      by_cases hRP : R = P
      · subst hRP
        exact absurd (ord_nonneg_of_holAt hhol) (not_le.mpr hlt)
      · exact hR hRP
  choose! ε hε hev using loc
  obtain ⟨t, htV, hcov⟩ := hV.isClosed_compl.isCompact.elim_nhds_subcover
    (fun P => {R | S.HolAt 0 x R → ε P ≤ ‖x R‖}) (fun P hP => hev P hP)
  rcases t.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun P hP _ => ?_⟩
    have := hcov hP
    simp [he] at this
  · obtain ⟨P₀, hP₀, hmin⟩ := t.exists_min_image ε hne
    refine ⟨ε P₀, hε P₀ (htV P₀ hP₀), fun P hP hhol => ?_⟩
    obtain ⟨R, hR, hPR⟩ := mem_iUnion₂.mp (hcov hP)
    exact (hmin R hR).trans (hPR hhol)

private lemma analyticAt_coeff_prod {ι : Type*} (I : Finset ι) (c : ι → ℂ → ℂ) {z : ℂ}
    (hc : ∀ i ∈ I, AnalyticAt ℂ (c i) z) (j : ℕ) :
    AnalyticAt ℂ (fun w => (∏ i ∈ I, (X - C (c i w))).coeff j) z := by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, coeff_mul]
    refine Finset.analyticAt_fun_sum _ fun p _ =>
      AnalyticAt.mul ?_ (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi)) _)
    simp only [coeff_sub, coeff_C]
    split_ifs
    · exact analyticAt_const.sub (hc a (Finset.mem_insert_self a s))
    · simp only [sub_zero]; exact analyticAt_const

private lemma sum_coeff_prod {ι : Type*} (I : Finset ι) (c : ι → ℂ → ℂ) (z Y : ℂ) :
    ∑ j ∈ Finset.range (I.card + 1), (∏ i ∈ I, (X - C (c i z))).coeff j * Y ^ j = ∏ i ∈ I, (Y - c i z) := by
  classical
  have hdeg : (∏ i ∈ I, (X - C (c i z))).natDegree < I.card + 1 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  rw [← eval_eq_sum_range' hdeg, eval_prod]
  simp

private theorem exists_sheet_of_enoughFunctions {S : Surf} (h : S.HasEnoughFunctions) (Q : S.C) :
    ∃ (x y : S.C → ℂ) (ψ : ℂ → S.C) (r : ℝ) (n : ℕ) (k : ℕ → ℂ → ℂ),
    0 < r ∧ S.Nice 0 x ∧ S.Nice 0 y ∧ S.Param ψ (ball 0 r) ∧ ψ 0 = Q ∧ (∀ z ∈ ball (0 : ℂ) r, x (ψ z) = z) ∧
    (∀ j, AnalyticOnNhd ℂ (k j) (ball 0 r)) ∧ ∀ P, S.HolAt 0 x P → x P ∈ ball (0 : ℂ) r → S.HolAt 0 y P ∧
      S.del 0 x P ≠ 0 ∧ ∑ j ∈ Finset.range n, k j (x P) * y P ^ j = indicator (ψ '' ball 0 r) 1 P := by
  classical
  obtain ⟨⟨x, D, hxn, hxd, hDQ, hD1⟩, hy⟩ := h Q
  set Z : Set S.C := {P | S.HolAt 0 x P ∧ x P = 0} with hZ
  have hZfin : Z.Finite := zeros_finite hxd
  have hQZ : Q ∈ Z := by
    have hord : S.ord 0 x Q = ((1 : ℤ) : WithTop ℤ) := by rw [hxd.2 Q, hDQ]
    have hhol : S.HolAt 0 x Q := hxn.2 Q (by rw [hord]; exact_mod_cast zero_le_one)
    refine ⟨hhol, ?_⟩
    by_contra hne
    have h0 := (ord_eq_zero_iff hhol).mpr hne
    rw [hord] at h0
    exact absurd h0 (by simp)
  set T : Finset S.C := hZfin.toFinset.erase Q with hT
  obtain ⟨y, hyn, hyQ, hyQ1, hyT⟩ := hy T (by simp [hT])
  have hTZ : ∀ P ∈ T, P ∈ Z ∧ P ≠ Q := fun P hP => by
    simp only [hT, Finset.mem_erase, Set.Finite.mem_toFinset] at hP
    exact ⟨hP.2, hP.1⟩
  have hyZ : ∀ P ∈ Z, S.HolAt 0 y P ∧ (P ≠ Q → y P = 0) := by
    intro P hP
    by_cases hPQ : P = Q
    · subst hPQ; exact ⟨hyQ, fun h => absurd rfl h⟩
    · have hPT : P ∈ T := by simp [hT, hPQ, hP]
      exact ⟨(hyT P hPT).1, fun _ => (hyT P hPT).2⟩
  have hpar : ∀ P ∈ Z, ∃ (ψ : ℂ → S.C) (U : Set ℂ), S.Param ψ U ∧ x P ∈ U ∧ ψ (x P) = P ∧
      ∀ z ∈ U, x (ψ z) = z ∧ S.del 0 x (ψ z) * S.jac ψ z = 1 :=
    fun P hP => S.exists_param hP.1 (del_ne_zero hxd hD1 hP.1 hP.2)
  choose! ψ U hψ hU0 hψ0 hψx using hpar
  have hU0' : ∀ P ∈ Z, (0 : ℂ) ∈ U P := fun P hP => by simpa [hP.2] using hU0 P hP
  have hψ0' : ∀ P ∈ Z, ψ P 0 = P := fun P hP => by simpa [hP.2] using hψ0 P hP
  have htend : ∀ P ∈ Z, Tendsto (ψ P) (𝓝 0) (𝓝 P) := fun P hP => by
    have := (hψ P hP).map_nhds (hU0' P hP)
    rw [hψ0' P hP] at this
    exact this.le
  have hcont : ∀ P ∈ Z, Tendsto (fun z => y (ψ P z)) (𝓝 0) (𝓝 (y P)) := fun P hP =>
    (((hyZ P hP).1.smoothAt.surfaceContDiffAt_of_smoothAt 0).continuousAt).tendsto.comp (htend P hP)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ P ∈ Z, z ∈ U P ∧ S.HolAt 0 y (ψ P z) ∧
      (P ≠ Q → y (ψ Q z) - y (ψ P z) ≠ 0) := by
    rw [Filter.eventually_all_finite hZfin]
    intro P hP
    refine Filter.Eventually.and ((hψ P hP).isOpen.mem_nhds (hU0' P hP))
      (((htend P hP).eventually (hyZ P hP).1.eventually).and ?_)
    by_cases hPQ : P = Q
    · exact Eventually.of_forall fun _ h => absurd hPQ h
    · have hl : Tendsto (fun z => y (ψ Q z) - y (ψ P z)) (𝓝 0) (𝓝 (y Q - y P)) :=
        (hcont Q hQZ).sub (hcont P hP)
      have h1 : y Q - y P ≠ 0 := by rw [hyQ1, (hyZ P hP).2 hPQ]; norm_num
      exact (hl.eventually_ne h1).mono fun _ h _ => h
  obtain ⟨ρ, hρ, hρev⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set V : Set S.C := ⋃ P ∈ Z, ψ P '' ball 0 ρ with hV
  have hVo : IsOpen V := isOpen_biUnion fun P hP =>
    ((hψ P hP).mono isOpen_ball fun z hz => (hρev z hz P hP).1).isOpen_image
  obtain ⟨ε, hε, hεV⟩ := exists_le_norm hxn hVo fun P h1 h2 =>
    mem_biUnion (show P ∈ Z from ⟨h1, h2⟩) ⟨0, mem_ball_self hρ, hψ0' P ⟨h1, h2⟩⟩
  set r := min ρ ε with hr
  have hrρ : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  set c : S.C → ℂ → ℂ := fun P z => y (ψ P z) with hc
  have hcan : ∀ P ∈ Z, ∀ z ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (c P) z := fun P hP z hz => by
    have := ((hψ P hP).holAt_iff (hρev z hz P hP).1).mp (hρev z hz P hP).2.1
    simpa [Surf.pull_zero, hc] using this
  refine ⟨x, y, ψ Q, r, T.card + 1,
    fun j z => (∏ i ∈ T, (X - C (c i z))).coeff j * (∏ i ∈ T, (c Q z - c i z))⁻¹,
    lt_min hρ hε, hxn, hyn, (hψ Q hQZ).mono isOpen_ball (fun z hz => (hρev z (hrρ hz) Q hQZ).1),
    hψ0' Q hQZ, fun z hz => (hψx Q hQZ z (hρev z (hrρ hz) Q hQZ).1).1, ?_, ?_⟩
  · intro j z hz
    have hz' := hrρ hz
    refine (analyticAt_coeff_prod T c (fun i hi => hcan i (hTZ i hi).1 z hz') j).mul ?_
    refine AnalyticAt.inv ?_ ?_
    · exact Finset.analyticAt_fun_prod T fun i hi => (hcan Q hQZ z hz').sub (hcan i (hTZ i hi).1 z hz')
    · exact Finset.prod_ne_zero_iff.mpr fun i hi => (hρev z hz' i (hTZ i hi).1).2.2 (hTZ i hi).2
  · intro P hPx hPr
    have hPV : P ∈ V := by
      by_contra hPV
      have h1 := hεV P hPV hPx
      have h2 : ‖x P‖ < r := by simpa using hPr
      exact absurd (h1.trans_lt (h2.trans_le (min_le_right _ _))) (lt_irrefl _)
    obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion₂.mp hPV
    have hwU := (hρev w hw i hi).1
    have hxw : x (ψ i w) = w := (hψx i hi w hwU).1
    have hden : ∏ t ∈ T, (c Q w - c t w) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t ht => (hρev w hw t (hTZ t ht).1).2.2 (hTZ t ht).2
    refine ⟨(hρev w hw i hi).2.1, left_ne_zero_of_mul_eq_one (hψx i hi w hwU).2, ?_⟩
    rw [hxw]
    have hsum : ∑ j ∈ Finset.range (T.card + 1),
        (∏ t ∈ T, (X - C (c t w))).coeff j * (∏ t ∈ T, (c Q w - c t w))⁻¹ * y (ψ i w) ^ j =
        (∏ t ∈ T, (c i w - c t w)) * (∏ t ∈ T, (c Q w - c t w))⁻¹ := by
      rw [← sum_coeff_prod T c w (c i w), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc]; ring
    rw [hsum]
    by_cases hiQ : i = Q
    · subst hiQ
      rw [indicator_of_mem (mem_image_of_mem _ (hxw ▸ hPr)), mul_inv_cancel₀ hden]
      rfl
    · have hiT : i ∈ T := by simp [hT, hiQ, hi]
      rw [Finset.prod_eq_zero hiT (sub_self _), zero_mul, indicator_of_notMem]
      rintro ⟨w', hw', he⟩
      have h1 := (hψx Q hQZ w' (hρev w' (hrρ hw') Q hQZ).1).1
      rw [he, hxw] at h1
      subst h1
      exact (hρev _ hw i hi).2.2 hiQ (by rw [he, sub_self])

end AbcNumberFields.Torelli.CoordinateFunctionSheets

namespace AbcNumberFields.Torelli

theorem sheetSeparationLemmas_holds : SheetSeparationLemmasOf₂ := by
  intro _
  exact ⟨fun h Q => CoordinateFunctionSheets.exists_sheet_of_enoughFunctions h Q⟩

end AbcNumberFields.Torelli
