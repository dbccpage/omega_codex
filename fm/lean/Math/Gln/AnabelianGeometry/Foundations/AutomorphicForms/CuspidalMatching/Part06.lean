import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.ContragredientSpan
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.FrobeniusInvariance
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem isomorphismImplication_holds : IsomorphismImplication := by
  intro oc ke ks pr rs o2 cl cp sp ze on l _ ka K _ _ _ C _ S j W h hl c1 hW hd
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq ((C.p ^ C.f : ℕ) : PadicAlgCl l) two_pos
  obtain ⟨e0⟩ := nonempty_padicAlgCl_ringEquiv_complex₂ oc j
  let io : PadicAlgCl l →+* ℂ := e0
  obtain ⟨-, -, -, -, -, -, -, rt, -⟩ := ke
  obtain ⟨-, hav, hmg, xi, -, xm, ho, -⟩ := ks
  have av := hav l ka K C S j sq h hl hsq
  have rs := rs l ka K C S j sq h hl hsq
  have cl := cl l ka K C S j sq h hl hsq
  obtain ⟨n₀, hp⟩ := exists_place_deg_eq_of_le xm h hl av W hW c1
  obtain ⟨p₁, p11, p12⟩ := Nat.exists_infinite_primes (n₀ + W.d + 1)
  obtain ⟨p₂, p21, p22⟩ := Nat.exists_infinite_primes (p₁ + 1)
  obtain ⟨v₁, v11, rfl⟩ := hp p₁ (by omega)
  obtain ⟨v₂, v21, rfl⟩ := hp p₂ (by omega)
  obtain ⟨x1, Sw, w1, w2⟩ := on l ka K C S j sq h hl hsq W hW c1 hd v₁ v11 p12 (by omega)
  have hA : Cusp W.d sq S (W.sat ka) := (cl _ _).2 v₁ v₂ (by rintro rfl; omega) x1 (on l ka K C S j sq h hl hsq W hW c1 hd v₂ v21 p22 (by omega)).1
  refine ⟨?_, ?_⟩
  · obtain ⟨E, b, e1, e2⟩ := rs.1 _ _ hA
    refine ⟨E, b, e1, fun n z hz => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp [system_ev_degree_zero], fun i => by cases i <;> simp [Multiset.esymm, Multiset.powersetCard_zero_right], by simp⟩
    obtain ⟨V, ⟨⟨u, a, c⟩, x, d, -⟩, -⟩ := ((av.1 n hn).2 z hz).2.2
    obtain ⟨A', a1, a2, a3⟩ := e2 V x
    refine ⟨A'.map (· ^ (n / V.deg)), by rw [eigenvalues_eq_satake_map_pow rt h av W c1 hn hz a V c d, a1]; simp, esymm_map_pow_mem E A' a2 _, fun y hy => ?_⟩
    obtain ⟨y, hy', rfl⟩ := Multiset.mem_map.1 hy
    have b1 := (a3 y hy').1.pow (n / V.deg)
    have b2 := (a3 y hy').2.pow (n / V.deg)
    rw [mul_pow, ← pow_mul, mul_assoc, Nat.mul_div_cancel' d] at b1 b2
    exact ⟨b1, by rwa [← inv_pow]⟩
  obtain ⟨b, N, M, w, g, A₁, c₁, A₂, c₂, hb, hw, g1, wb, g2, a1, a2, H⟩ := cp l ka K C S j sq h hl hsq _ _ hA
  obtain ⟨S₁, N₁, R, Pp, F, p1, p2, p3, -, p4, -, p7⟩ := pr l ka K C S j 2 b g h hl hb g1 g2
  obtain rfl := p4 le_rfl
  have hB : ∀ i, ∃ k, Cusp k sq S (Sum.elim A₁ A₂ i) ∧ ¬ (W.sat ka).IsUnramifiedTwist₂ S (Sum.elim A₁ A₂ i) := by
    rintro (i | i)
    · exact ⟨_, a1 i⟩
    · obtain ⟨k, x, y⟩ := a2 i
      refine ⟨k, y, fun ⟨c, hc⟩ => x.ne ?_⟩
      rw [← card_satake_eq_of_cusp hA v11, ← card_satake_eq_of_cusp y v11, show A₂ i v₁ = _ from hc v₁ v11]; simp [Sat.tw]
  choose k hB hB' using hB
  choose S₂ N₂ n₂ R₂ mu q1 q2 q3 q4 q5 using fun i => sp l ka K C _ j sq h hl hsq _ _ ((cl _ _).1 (hB i)).1
  obtain ⟨S', N', T, s1, s2, hT, t1⟩ := exists_common_list_mem_traceSpanOfDvdDegree (S := S₁ ∪ (Sw ∪ ⋃ i, S₂ i)) (fun S' x y => have := admissible_of_subset_of_finite h (p1.trans (Set.subset_union_left.trans x)) y
      ⟨hav l ka K C S' j sq this hl hsq, hmg l ka K C S' j sq this hl hsq⟩) (p2.union (w1.union (Set.finite_iUnion q2)))
      (Sum.elim (fun r => (R r).tr) fun i => (Sum.elim A₁ A₂ i).inv.av C) (by
    rintro (r | i)
    · exact eventuallyInPureSimpleTraceSpan_of_tr_eq p2 (R r) (p3.1 r) _ fun _ _ _ _ => rfl
    · exact ⟨_, _, R₂ i, q2 i, (q3 i).1, (eventually_ge_atTop (n₂ i)).mono fun n hn => ⟨mu i n, by simp, q5 i n hn⟩⟩)
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff] at s1
  obtain ⟨s1, s3, s4⟩ := s1
  have s0 := p1.trans s1
  have h' := admissible_of_subset_of_finite h s0 s2
  have av' := hav l ka K C S' j sq h' hl hsq
  have mg' := hmg l ka K C S' j sq h' hl hsq
  have pu : (restrictSystemToLargerSet W s0).Pure := pure_of_forall_norm_ev_eq_one _ fun io n hn z hz y hy => by
    obtain ⟨V, ⟨⟨u, a, c⟩, x, d, -⟩, -⟩ := ((av'.1 n hn).2 z hz).2.2
    rw [eigenvalues_eq_satake_map_pow rt h' av' _ c1 hn hz a V c d] at hy
    obtain ⟨y, hy', rfl⟩ := Multiset.mem_map.1 hy
    simp [w2 io V (fun y => x (s3 y)) y hy']
  have wa : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, W.tr n z = (W.sat ka).av C n z := fun n hn z hz => (av.2.2.2.2 W).2 c1 n hn z (XQ_antitone s0 hz)
  obtain rfl : w = b := wb fun c hc => by
    obtain ⟨e, e1, e2, -, e3⟩ := exists_eventually_abs_mean_norm_sq_sub_le h' av' hsq (o2 l ka K C S' j sq h' hl hsq) (cusp_mono_of_subset hA s0 fun _ _ => rfl) io
    obtain ⟨n, G⟩ := eventually_atTop.1 ((e3 (1 / 4) (by norm_num)).and ((eventually_mean_norm_sq_trace_sub_one_le ho h' hl av' _ ⟨hW, pu⟩ c1 io (1 / 4) (by norm_num)).and (eventually_ge_atTop 1)))
    obtain ⟨g1, g2, hn⟩ := G (e * n) (Nat.le_mul_of_pos_left _ e1)
    rw [Finset.sum_congr rfl (g := fun z => ‖io ((W.sat ka).av C (e * n) z)‖ ^ 2) fun z hz => by rw [← wa _ hn z ((mem_rationalPointFinset av' hn).1 hz)]; rfl] at g2
    have : (e : ℝ) < 2 := by linarith [(abs_le.1 (g1 (dvd_mul_right _ _))).1, (abs_le.1 g2).2]
    have : e < 2 := by exact_mod_cast this
    simpa [show e = 1 by omega] using (e2 c).1 fun V hV => hc V fun y => hV (s0 y)
  obtain ⟨D, d1, -, d2, -, d3⟩ := (hmg l ka K C S j sq h hl hsq).2.2 W 1 S' (by simp) s0 (-1)
  have d1 := d1.trans c1
  obtain ⟨M', U, hU, rfl, u2⟩ := exists_list_starting_with_traceSpan_le av' mg' T hT D ⟨d2 hW, pure_of_forall_norm_ev_eq_one _ fun io n hn z hz y hy => by
    rw [d3 n hn z (XQ_antitone s0 hz)] at hy
    obtain ⟨y, hy', rfl⟩ := Multiset.mem_map.1 hy
    simp [pu io n z hz y hy']⟩ d1
  have t0 : ∀ n, 1 ≤ n → ∀ y ∈ RationalChartPoints C S' n, (U 0).tr n y = (W.sat ka).inv.av C n y := fun n hn z hz => by
    have hz := XQ_antitone s0 hz
    obtain ⟨V, ⟨⟨u, a, c⟩, x, d, -⟩, -⟩ := ((av.1 n hn).2 z hz).2.2
    rw [Sys.tr, d3 n hn z hz, eigenvalues_eq_satake_map_pow rt h av _ c1 hn hz a V c d, av_eq_powerSum h _ _ a V c]
    simp [psm, Sat.inv]
  have t2 : ∀ᶠ n in atTop, ∀ i, _ ∈ traceSpanOfDvdDegree U n := (t1.and (eventually_ge_atTop 1)).mono fun n x i => u2 n x.2 (x.1 i)
  have z0 := eventually_all.2 fun i => eventually_mem_traceSpan_index_ne_zero ho h hl av av' s0 s2 hsq (o2 l ka K C S j sq h hl hsq) cl rs (ze l ka K C S' j sq h' hl hsq) hA (hB i) (hB' i) U hU d1 io t0
    (fun V hV a ha => q4 i V (fun y => hV (s4 i y)) a ha io) (t2.mono fun n x => x (.inr i))
  have main : ∀ᶠ n in atTop, ∃ u : ClosureCoordinateTuple C → Fin (M' + 1) → PadicAlgCl l, ∀ x ∈ RationalChartPoints C S' n, u x 0 = W.tr n x ∧ ∀ y ∈ RationalChartPoints C S' n, j (g n ![x, y]) = ∑ ρ, u x ρ * (U ρ).tr n y := by
    filter_upwards [t2, z0, eventually_ge_atTop 1, eventually_coeff_zero_eq_of_trace_sum_eq ho xi h' hl av' mg' U hU d1 io, system_traces_independent_off_few_primitive ho h' hl av' U hU io 1] with n b1 b2 hn b3 b4
    have : ∀ x ∈ RationalChartPoints C S' n, (fun y => j (g n ![x, y])) ∈ traceSpanOfDvdDegree U n := fun x hx =>
      mem_traceSpanOfSystems_congr (sum_mul_mem_traceSpanOfSystems Finset.univ (fun I : Fin 2 → Fin N₁ => j (exponentialPolynomialValue (Pp I) (n / Finset.univ.lcm fun i => (R (I i)).c)) * (R (I 0)).tr n x) _ fun I _ => b1 (.inl (I 1))) fun y hy => by
        rw [p7 n hn _ (by simp [XQ_antitone s1 hx, XQ_antitone s1 hy]) (by simp)]
        exact Finset.sum_congr rfl fun I _ => by simp [mul_assoc]
    choose! u _ m using this
    beta_reduce at m
    refine ⟨u, fun x hx => ⟨?_, m x hx⟩⟩
    have i0 : ∀ i, u (th C i x) 0 = u x 0 := fun i => by
      induction i with
      | zero => congr 1; ext; simp [th]
      | succ i ih =>
        have hx' := frobeniusTwist_mem_rationalChartPoints av' hn hx i
        rw [← ih, ← frobeniusTwist_frobeniusTwist]
        refine (b3 _ _ fun y hy => ?_).symm
        rw [← m _ hx' y hy, ← m _ (frobeniusTwist_mem_rationalChartPoints av' hn hx' 1) _ (frobeniusTwist_mem_rationalChartPoints av' hn hy 1), apply_th_pair_eq_of_RP h av g1 hn (XQ_antitone s0 hx') (XQ_antitone s0 hy)]
    obtain ⟨ν, n1, n2⟩ := add_mem (sum_mul_mem_traceSpanOfSystems Finset.univ (fun i => c₁ i * (A₁ i).av C n x) _ fun i _ => b2 (.inl i))
      (sum_mul_mem_traceSpanOfSystems Finset.univ (fun i : Fin M × Fin M => c₂ n i.1 i.2 * (A₂ i.1).av C n x) _ fun i _ => b2 (.inr i.2))
    have := b4 ((rationalPointFinset C S' n).filter fun y => ¬ (Prim C n y ∧ Apart C x y)) (Finset.filter_subset _ _) (by
      refine (Finset.card_le_card fun y hy => ?_).trans ((card_filter_not_apart_le hn (rationalPointFinset C S' n) (fun y hy => (mem_rationalPointFinset av' hn).1 hy) x ((mem_rationalPointFinset av' hn).2 hx)).trans (by omega))
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1.1, fun z => hy.1.2 ⟨hy.2, z.1⟩⟩) (∑ i ∈ Finset.range w, u (th C i x) - ν - Pi.single 0 (w * W.tr n x)) (fun y hy hy' => by
        have z : Prim C n y ∧ Apart C x y := by_contra fun z => hy' (Finset.mem_filter.2 ⟨hy, z⟩)
        have hy := (mem_rationalPointFinset av' hn).1 hy
        have e := H n hn x (XQ_antitone s0 hx) y (XQ_antitone s0 hy) z.1 z.2
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm, ← n2 y hy, ← Finset.sum_congr rfl fun i _ => m _ (frobeniusTwist_mem_rationalChartPoints av' hn hx i) y hy, e, t0 n hn y hy, wa n hn x hx]
        simp [Fintype.sum_prod_type]) 0 (by rw [d1]; exact one_dvd _)
    have w0 : (w : PadicAlgCl l) ≠ 0 := by exact_mod_cast (by omega : w ≠ 0)
    simpa [i0, n1 0 (by simp), sub_eq_zero, w0] using this
  obtain ⟨n₁, main⟩ := eventually_atTop.1 main
  choose! u hu using main
  refine ⟨S', M', n₁, U, g, fun i n x => u n x i.succ, s0, s2, hU, d1, g1.imp fun L hL n a b x hx => hL n a b x fun i => XQ_antitone s0 (hx i), fun n hn x hx y hy => ?_⟩
  rw [(hu n hn x hx).2 y hy, Fin.sum_univ_succ, (hu n hn x hx).1]
end PadicSections.G.FunctionFieldLanglands
