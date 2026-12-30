import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.PairAsymptotics
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem converseTheoremImplication_holds : ConverseTheoremImplication := by
  intro oc ke ks o2 cl sp cv l _ ka K _ _ _ C _ S j sq h hl hsq W hW c1 hd v v1 v2 v3
  obtain ⟨e0⟩ := nonempty_padicAlgCl_ringEquiv_complex₂ oc j
  obtain ⟨-, -, -, -, rc, -, -, rt, -⟩ := ke
  obtain ⟨-, hav, hmg, -, -, xm, ho, -⟩ := ks
  obtain ⟨s, k, A, la, hA, H⟩ := cv l ka K C S j sq h hl hsq W c1 hW.1 hd v v1 v2 v3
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
  have e1 : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, W'.tr n z = ∑ i, la i ^ n * (A i).av C n z := fun n hn z hz =>
    ((av.2.2.2.2 W').2 c1 n hn z hz).trans (satake_value_eq_sum_of_twist_sum h' av _ A la (fun V hV => H V fun x => hV (s3 x)) hn hz)
  have pu : W'.Pure := pure_of_eventually_mem_traceSpanOfDvdDegree xm h' hl av (hmg l ka K C S' j sq h' hl hsq) W' hW c1 hd T hT (by
    filter_upwards [t1, eventually_ge_atTop 1] with n a hn
    exact mem_traceSpanOfSystems_congr (sum_mul_mem_traceSpanOfSystems _ _ _ fun i _ => a i) (e1 n hn))
  have dg := FunctionFieldLFunctionRoots₂.one_le_place_deg h.2.2.2.1
  have sa : ∀ V : P ka K, V.1 ∉ S' → (W.sat ka V).card = W.d ∧ ∀ io : PadicAlgCl l →+* ℂ, ∀ a ∈ W.sat ka V, ‖io a‖ = 1 := fun V hV => by
    obtain ⟨z, hz, u, a, b⟩ := av.2.1 V hV
    have : W'.ev V.deg z = W'.sat ka V := by simpa [Nat.div_self (dg V)] using eigenvalues_eq_satake_map_pow rt h' av W' c1 (dg V) hz a V b dvd_rfl
    rw [← show _ = W.sat ka V from this]
    exact ⟨(((av.2.2.2.2 W').1 _ (dg V) z hz).1 (c1 ▸ one_dvd _ : W.c ∣ _)).1, fun io => pu io _ z hz⟩
  refine ⟨?_, S', s2, fun io V hV => (sa V hV).2 io⟩
  obtain ⟨V, hV⟩ : ∃ V : P ka K, V.1 ∉ S' := let ⟨n, x⟩ := exists_place_deg_eq_of_le xm h' hl av W' hW c1; (x n le_rfl).imp fun _ y => y.1
  have hV' : V.1 ∉ insert v.1 S := fun x => hV (s3 x)
  let io : PadicAlgCl l →+* ℂ := e0
  have l1 : ∀ i, ‖io (la i)‖ = 1 := fun i => by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (card_satake_eq_of_cusp (hA i) hV' ▸ (hA i).1 : 0 < (A i V).card)
    have := (sa V hV).2 io (la i ^ V.deg * a) (by rw [H V hV']; exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ ha⟩)
    rw [map_mul, norm_mul, q4 i V (fun x => hV (s4 i x)) a ha io, mul_one, map_pow] at this
    exact norm_eq_one_of_norm_pow_eq_one (dg V) this
  have hA' := fun i => cusp_mono_of_subset (hA i) s3 fun _ _ => rfl
  choose e m x x1 x2 x3 x4 using fun i i' => pairing_eventually_mean_mul_conj_sub_le h' av hsq (o2 l ka K C S' j sq h' hl hsq) (cl l ka K C S' j sq h' hl hsq) ⟨V, hV⟩ (hA' i) (hA' i') io
  have key : ∀ ε : ℝ, 0 < ε → ∑ i, ∑ i', (m i i' : ℝ) ≤ 1 + ε * (1 + ∑ i, ∑ i', (1 + m i i' : ℝ)) := fun ε hε => by
    obtain ⟨n₀, G⟩ := eventually_atTop.1 ((eventually_all.2 fun i => eventually_all.2 fun i' => x4 i i' ε hε).and ((eventually_mean_norm_sq_trace_sub_one_le ho h' hl av W' ⟨hW, pu⟩ c1 io ε hε).and (eventually_ge_atTop 1)))
    obtain ⟨n, n1, n2, n3⟩ := rc (Finset.univ.image fun p : Fin s × Fin s => io (la p.1) * conj (io (la p.2)) * x p.1 p.2) ε (∏ p : Fin s × Fin s, e p.1 p.2) n₀ hε
      (Nat.succ_le_of_lt (Finset.prod_pos fun p _ => x1 _ _)) (by simp only [Finset.mem_image]; rintro _ ⟨p, -, rfl⟩; simp [l1, x3])
    obtain ⟨g1, g2, hn⟩ := G n n1
    rw [Finset.sum_congr rfl (g := fun z => ‖∑ i, io (la i) ^ n * io ((A i).av C n z)‖ ^ 2) fun z hz => by rw [e1 n hn z ((mem_rationalPointFinset av hn).1 hz)]; simp] at g2
    have : |(∑ z ∈ rationalPointFinset C S' n, ‖∑ i, io (la i) ^ n * io ((A i).av C n z)‖ ^ 2) / fieldCardPow C n - ∑ i, ∑ i', (m i i' : ℝ)| ≤ ε * ∑ i, ∑ i', (1 + m i i' : ℝ) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, sum_norm_sq_sum_eq_sum_gram]
      push_cast
      simp only [Finset.sum_div Finset.univ, ← Finset.sum_sub_distrib, Finset.mul_sum Finset.univ]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ => ?_))
      have b1 := g1 i i' ((Finset.dvd_prod_of_mem (fun p : Fin s × Fin s => e p.1 p.2) (Finset.mem_univ (i, i'))).trans n2)
      have b2 := n3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, i')))
      rw [mul_div_assoc]
      generalize (∑ z ∈ rationalPointFinset C S' n, io ((A i).av C n z) * conj (io ((A i').av C n z))) / (fieldCardPow C n : ℂ) = g at b1 ⊢
      rw [show io (la i) ^ n * conj (io (la i') ^ n) * g - m i i' = io (la i) ^ n * conj (io (la i') ^ n) * (g - m i i' * x i i' ^ n) + m i i' * ((io (la i) * conj (io (la i')) * x i i') ^ n - 1) by
        rw [map_pow]; ring]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_conj, norm_pow, l1, one_pow, one_mul, Complex.norm_natCast]
      nlinarith [(Nat.cast_nonneg (m i i') : (0 : ℝ) ≤ _)]
    nlinarith [(abs_le.1 this).1, (abs_le.1 g2).2]
  have s5 : (s : ℝ) < 2 := by
    have p : 0 < 1 + ∑ i, ∑ i', (1 + m i i' : ℝ) := by positivity
    have := key (1 / 2 / _) (div_pos one_half_pos p)
    rw [div_mul_cancel₀ _ p.ne'] at this
    have b : ∑ i : Fin s, (1 : ℝ) ≤ ∑ i, ∑ i', (m i i' : ℝ) := Finset.sum_le_sum fun i _ =>
      le_trans (by exact_mod_cast x2 i i rfl) (Finset.single_le_sum (f := fun i' => (m i i' : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ i))
    simp at b; linarith
  have cd := (sa V hV).1
  have fo : IsOfFinOrder (W.sat ka V).prod := by
    unfold Sys.sat; split_ifs
    · exact isOfFinOrder_charpoly_roots_prod W hd _
    · simp
  rw [H V hV'] at cd fo
  obtain rfl : s = 1 := by
    have : s < 2 := by exact_mod_cast s5
    have d := hW.1
    rcases Nat.eq_zero_or_pos s with rfl | x
    · simp at cd; omega
    · omega
  simp only [Fin.sum_univ_one] at H cd fo
  have cl0 := (cl l ka K C _ j sq h0 hl hsq _ _).1 (hA 0)
  rw [Sat.tw, Multiset.card_map, card_satake_eq_of_cusp (hA 0) hV'] at cd
  rw [Sat.tw, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', card_satake_eq_of_cusp (hA 0) hV', ← pow_mul] at fo
  refine cd ▸ cusp_mono_of_subset (cl0.2.1 (la 0) ?_) subset_rfl fun V hV => (H V hV).symm
  obtain ⟨a, a0, a1⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
  obtain ⟨b, b0, b1⟩ := isOfFinOrder_iff_pow_eq_one.1 (cl0.2.2 V hV')
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨V.deg * k 0 * a * b, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (dg V) (hA 0).1) a0) b0, ?_⟩
  have := congrArg (· ^ b) a1
  simp only [mul_pow, one_pow] at this
  rwa [pow_right_comm (A 0 V).prod, b1, one_pow, mul_one, ← pow_mul, ← pow_mul, ← mul_assoc] at this
end PadicSections.G.FunctionFieldLanglands
