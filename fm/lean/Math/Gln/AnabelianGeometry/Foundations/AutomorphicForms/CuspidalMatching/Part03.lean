import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.PowerSums
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent ConjugateConstituents CuspidalMatchingPowerSums
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem isOfFinOrder_of_twist_prod {Om : Type} [Field Om] {A : Sat ka K Om} {u : Om} {V : P ka K} (dg : 1 ≤ V.deg) (c : 1 ≤ (A V).card) (f : IsOfFinOrder (A V).prod) (fo : IsOfFinOrder (A.tw u V).prod) : IsOfFinOrder u := by
  rw [Sat.tw, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', ← pow_mul] at fo
  obtain ⟨a, a0, a1⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
  obtain ⟨b, b0, b1⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨V.deg * (A V).card * a * b, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos dg c) a0) b0, ?_⟩
  have := congrArg (· ^ b) a1
  simp only [mul_pow, one_pow] at this
  rwa [pow_right_comm (A V).prod, b1, one_pow, mul_one, ← pow_mul, ← pow_mul, ← mul_assoc] at this
theorem rank_eq_degree_mul_rank_of_induced [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) {W T : Sys C l S} (I : HasInducedTraces W T) : W.d = T.c * T.d := by
  obtain ⟨g, k, z, s, hk, hz, -⟩ := (dense h T.hc).nonempty
  have hn := Nat.mul_pos T.hc hk
  rw [← (((av.2.2.2.2 W).1 _ hn z hz).1 (I.1 ▸ one_dvd _)).1, in_ev av I hn (dvd_mul_right _ _) hz, Multiset.card_sum]
  simp [fun i => (((av.2.2.2.2 T).1 _ hn _ (frobeniusTwist_mem_rationalChartPoints av hn hz i)).1 (dvd_mul_right _ _)).1]
theorem boundedDegreeExtensionImplication_holds : BoundedDegreeExtensionImplication := by
  intro _ oc ke ks o2 cl sp cv l _ ka K _ _ _ C _ S j sq h hl hsq U W hU c1 hd hI hm v v1 v2 v3
  obtain ⟨e0⟩ := nonempty_padicAlgCl_ringEquiv_complex₂ oc j
  obtain ⟨-, e3, -⟩ := ke
  obtain ⟨-, hav, hmg, -, -, xm, ho, -⟩ := ks
  obtain ⟨F, hF⟩ := exF h
  have d1 : 1 ≤ W.d := rank_eq_degree_mul_rank_of_induced h (hav l ka K C S j sq h hl hsq) ⟨c1, hI⟩ ▸ Nat.mul_pos U.hc hU.1
  obtain ⟨s, k, A, la, hA, H⟩ := cv l ka K C S j sq h hl hsq W c1 d1 hd v v1 v2 v3
  have f0 := h.2.2.2.2.1.insert v.1
  have h0 := admissible_of_subset_of_finite h (Set.subset_insert _ _) f0
  choose S₂ N₂ n₂ R₂ mu q1 q2 q3 q4 q5 using fun i => sp l ka K C _ j sq h0 hl hsq _ _ (hA i)
  obtain ⟨S', N, T, s1, s2, hT, t1⟩ := exists_common_list_mem_traceSpanOfDvdDegree (S := insert v.1 S ∪ ⋃ i, S₂ i) (fun S' x y => have := admissible_of_subset_of_finite h0 (Set.subset_union_left.trans x) y
      ⟨hav l ka K C S' j sq this hl hsq, hmg l ka K C S' j sq this hl hsq⟩) (f0.union (Set.finite_iUnion q2)) (fun i => (A i).av C)
    fun i => ⟨_, _, R₂ i, q2 i, (q3 i).1, (eventually_ge_atTop (n₂ i)).mono fun n hn => ⟨mu i n, by simp, q5 i n hn⟩⟩
  have s3 : insert v.1 S ⊆ S' := Set.subset_union_left.trans s1
  have s4 : ∀ i, S₂ i ⊆ S' := fun i => ((Set.subset_iUnion S₂ i).trans Set.subset_union_right).trans s1
  have s0 : S ⊆ S' := (Set.subset_insert _ _).trans s3
  have h' := admissible_of_subset_of_finite h s0 s2
  have av := hav l ka K C S' j sq h' hl hsq
  let W' := restrictSystemToLargerSet W s0
  let U' := restrictSystemToLargerSet U s0
  have I : HasInducedTraces W' U' := ⟨c1, fun n hn z hz => hI n hn z (XQ_antitone s0 hz)⟩
  have m : HasMinimalFieldOfDefinition h' F U' := (hasMinimalFieldOfDefinition_iff h hl hU hF).2 hm
  have e1 : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, W'.tr n z = ∑ i, la i ^ n * (A i).av C n z := fun n hn z hz =>
    ((av.2.2.2.2 W').2 c1 n hn z hz).trans (satake_value_eq_sum_of_twist_sum h' av _ A la (fun V hV => H V fun x => hV (s3 x)) hn hz)
  obtain ⟨ρ, hρ⟩ := hit h' xm hl I hU hF m T (fun i => (hT.1 i).1) (by
    filter_upwards [t1, eventually_ge_atTop 1] with n a hn
    exact (mem_traceSpanOfSystems_congr (sum_mul_mem_traceSpanOfSystems _ _ _ fun i _ => a i) (e1 n hn)).imp fun _ x => x.2)
  obtain ⟨pU, pu⟩ := CuspidalMatchingPowerSums.pure h' av I hd hU (hT.1 ρ) hρ
  have sa : ∀ V : P ka K, V.1 ∉ S' → ∀ io : PadicAlgCl l →+* ℂ, ∀ a ∈ W.sat ka V, ‖io a‖ = 1 := fun V hV io => by
    obtain ⟨-, -, z, hz, a⟩ := sat h' av W' c1 V hV
    rw [show W.sat ka V = _ from a W' c1]; exact pu io _ z hz
  refine ⟨?_, S', s2, fun io V hV => sa V hV io⟩
  obtain ⟨V, hV⟩ : ∃ V : P ka K, V.1 ∉ S' := let ⟨n, x⟩ := exists_place_deg_eq_of_large h' av xm hl; (x n le_rfl).imp fun _ y => y.1
  obtain ⟨dg, cd, -⟩ := sat h' av W' c1 V hV
  change (W.sat ka V).card = W.d at cd
  have hV' : V.1 ∉ insert v.1 S := fun x => hV (s3 x)
  let io : PadicAlgCl l →+* ℂ := e0
  have l1 : ∀ i, ‖io (la i)‖ = 1 := fun i => by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (card_satake_eq_of_cusp (hA i) hV' ▸ (hA i).1 : 0 < (A i V).card)
    have := sa V hV io (la i ^ V.deg * a) (by rw [H V hV']; exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ ha⟩)
    rw [map_mul, norm_mul, q4 i V (fun x => hV (s4 i x)) a ha io, mul_one, map_pow] at this
    exact norm_eq_one_of_norm_pow_eq_one dg this
  have hA' := fun i => cusp_mono_of_subset (hA i) s3 fun _ _ => rfl
  choose M x1 x2 using fun i i' => pair h' av hsq (o2 l ka K C S' j sq h' hl hsq) (cl l ka K C S' j sq h' hl hsq) ⟨V, hV⟩ (hA' i) (hA' i') io
  obtain ⟨M₀, y1, y2⟩ := CuspidalMatchingPowerSums.mu U.hc
  let x : Fin s → Fin s → ℂˣ := fun i i' => Units.mk0 (io (la i) * conj (io (la i'))) (norm_pos_iff.1 (by simp [l1]))
  have key := cnt e3 (∑ i, ∑ i', (M i i').map (x i i' * ·)) M₀ (by
    have a : ∀ i i', Tendsto (fun n => (x i i' : ℂ) ^ n * ((∑ z ∈ rationalPointFinset C S' n, io ((A i).av C n z) * conj (io ((A i').av C n z))) / fieldCardPow C n - ps (M i i') n)) atTop (𝓝 0) := fun i i' => by
      have := x2 i i'
      rw [tendsto_zero_iff_norm_tendsto_zero] at this ⊢
      simpa [x, l1] using this
    have b := (mass h' av ho hl I hU pU hF m io).sub (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun i' _ => a i i')
    simp only [Finset.sum_const_zero, sub_zero] at b
    refine b.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Finset.sum_congr rfl (g := fun z => ‖∑ i, io (la i) ^ n * io ((A i).av C n z)‖ ^ 2) fun z hz => by rw [e1 n hn z ((mem_rationalPointFinset av hn).1 hz)]; simp, sum_norm_sq_sum_eq_sum_gram, y2]
    simp only [ps_sum, ps_map, Finset.sum_div Finset.univ, mul_sub, Finset.sum_sub_distrib, x, Units.val_mk0, mul_pow, map_pow, mul_div_assoc]
    show _ - (if U.c ∣ n then (U.c : ℂ) else 0) - _ = _
    ring)
  have s5 : s ≤ 1 := by
    rw [← y1, ← key, Multiset.count_sum']
    refine le_trans (by simp) (Finset.sum_le_sum (f := fun _ => 1) fun i _ => Multiset.count_pos.2 (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map.2 ⟨1, x1 i i rfl, Units.ext ?_⟩⟩))
    simp [x, Complex.mul_conj', l1]
  have fo : IsOfFinOrder (W.sat ka V).prod := by
    unfold Sys.sat; split_ifs
    · exact isOfFinOrder_charpoly_roots_prod W hd _
    · simp
  rw [H V hV'] at cd fo
  obtain rfl : s = 1 := by
    rcases Nat.eq_zero_or_pos s with rfl | x
    · simp at cd; omega
    · omega
  simp only [Fin.sum_univ_one] at H cd fo
  have cl0 := (cl l ka K C _ j sq h0 hl hsq _ _).1 (hA 0)
  rw [Sat.tw, Multiset.card_map] at cd
  have := isOfFinOrder_of_twist_prod dg (cd ▸ d1) (cl0.2.2 V hV') fo
  rw [card_satake_eq_of_cusp (hA 0) hV'] at cd
  exact cd ▸ cusp_mono_of_subset (cl0.2.1 (la 0) this) subset_rfl fun V hV => (H V hV).symm
end PadicSections.G.FunctionFieldLanglands
