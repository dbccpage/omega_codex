import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.TwistedTraces
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
theorem j4m_holds : J4m := by
  intro oc ke ks pr rs o2 cl cn sp l _ ka K _ _ _ C _ S j sq h hl hsq k A hA
  obtain ⟨e0⟩ := nonempty_padicAlgCl_ringEquiv_complex₂ oc j
  obtain ⟨e1, e3, e4, -⟩ := ke
  obtain ⟨-, hav, hmg, -, -, -, ho, -⟩ := ks
  have av := hav l ka K C S j sq h hl hsq
  obtain ⟨b, N, A₁, c₁, hb, htw, h1, h2, h3, h4⟩ := cn l ka K C S j sq h hl hsq k A hA
  have hA' : Cusp (k + 1) sq S A := by obtain ⟨φ, v, -, -, -, x, -⟩ := hA; exact ⟨by omega, φ, x⟩
  obtain ⟨c, c1, c2⟩ := exists_trace_eq_pow_mul_trace_of_twist h av (cl l ka K C S j sq h hl hsq) hA' (h1 0).1 htw
  have := isAlgebraic_rat_Qb
  choose Cb hCb using fun i => exists_bound_embeddings_of_isAlgebraic (j (c₁ i)) ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (c₁ i)).algHom j.toRatAlgHom)
  obtain ⟨s, hs⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (∑ i, Cb i)).eventually_lt_const (u := 1) (by simp)).exists
  obtain ⟨p, hp⟩ : ∃ p, 1 + (s + (s + p)) = b * (1 + s + s) := ⟨b * (1 + s + s) - (1 + s + s), by have := Nat.le_mul_of_pos_left (1 + s + s) hb; omega⟩
  obtain ⟨g, g1, g2, g3⟩ := h4 (1 + (s + (s + p))) (fun _ => true) (by
    simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hp]; push_cast; exact dvd_mul_right _ _)
  obtain ⟨S₁, N₁, R₁, Pp, F, p1, p2, p3, p4, -, ⟨n₁, x₁, -, p5, p6⟩, p7⟩ := pr l ka K C S j _ 1 g h hl le_rfl g1 g2
  choose S₂ N₂ n₂ R₂ mu q1 q2 q3 q4 q5 using fun i => sp l ka K C S j sq h hl hsq _ _ (h1 i).1
  obtain ⟨S', s1, s2, s3⟩ : ∃ S' : ValuationSubringSet K, S'.Finite ∧ S₁ ⊆ S' ∧ ∀ i, S₂ i ⊆ S' :=
    ⟨S₁ ∪ ⋃ i, S₂ i, p2.union (Set.finite_iUnion q2), Set.subset_union_left, fun i => (Set.subset_iUnion S₂ i).trans Set.subset_union_right⟩
  have s0 := p1.trans s2
  have h' := admissible_of_subset_of_finite h s0 s1
  have av' := hav l ka K C S' j sq h' hl hsq
  obtain ⟨M, T, o, κ, t1, t2⟩ := exists_twist_class_representatives av' (hmg l ka K C S' j sq h' hl hsq) (ι := Fin N₁ ⊕ (Σ i, Fin (N₂ i)))
    (Sum.elim (fun r => restrictSystemToLargerSet (R₁ r) s2) fun r => restrictSystemToLargerSet (R₂ r.1 r.2) (s3 _)) (by
      rintro (r | r)
      · exact ⟨(p3.1 r).1, fun io n z hz => (p3.1 r).2 io n z (XQ_antitone s2 hz)⟩
      · exact ⟨((q3 _).1 r.2).1, fun io n z hz => ((q3 _).1 r.2).2 io n z (XQ_antitone (s3 _) hz)⟩)
  have u1 : ∀ r n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, (R₁ r).tr n z = (if (R₁ r).c ∣ n then κ (.inl r) ^ n else 0) * (T (o (.inl r))).tr n z := fun r => (t2 (.inl r)).2
  have u2 : ∀ i r n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, (R₂ i r).tr n z = (if (R₂ i r).c ∣ n then κ (.inr ⟨i, r⟩) ^ n else 0) * (T (o (.inr ⟨i, r⟩))).tr n z := fun i r => (t2 (.inr ⟨i, r⟩)).2
  have u3 : ∀ i r, (T (o (.inr ⟨i, r⟩))).c ∣ (R₂ i r).c := fun i r => (t2 (.inr ⟨i, r⟩)).1
  clear t2
  obtain ⟨μ, m0, m1⟩ : ∃ μ : ℕ → Fin (N + 1) → Fin M → PadicAlgCl l, (∀ n i ρ, ¬ (T ρ).c ∣ n → μ n i ρ = 0) ∧
      ∀ᶠ n in atTop, ∀ i, ∀ x ∈ RationalChartPoints C S' n, (A₁ i).av C n x = ∑ ρ, μ n i ρ * (T ρ).tr n x := by
    refine ⟨fun n i ρ => ∑ r, if o (.inr ⟨i, r⟩) = ρ then mu i n r * (if (R₂ i r).c ∣ n then κ (.inr ⟨i, r⟩) ^ n else 0) else 0, fun n i ρ x => ?_, ?_⟩
    · refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with y z
      · exact absurd ((y ▸ u3 i r).trans z) x
      · simp
      · rfl
    · refine eventually_all.2 fun i => ?_
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (n₂ i)] with n a1 a2 x hx
      rw [q5 i n a2 x (XQ_antitone (s3 i) hx)]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (o (.inr ⟨i, r⟩)) (fun ρ _ y => by rw [if_neg y.symm, zero_mul]) (by simp), if_pos rfl, u2 i r n a1 x hx, mul_assoc]
  obtain ⟨d, d1, d2, d3⟩ : ∃ d, 1 ≤ d ∧ (∀ ρ, (T ρ).c ∣ d) ∧ ∀ r, (R₁ r).c ∣ d :=
    ⟨(∏ ρ, (T ρ).c) * ∏ r, (R₁ r).c, Nat.mul_pos (Finset.prod_pos fun ρ _ => (T ρ).hc) (Finset.prod_pos fun ρ _ => (R₁ ρ).hc),
      fun ρ => (Finset.dvd_prod_of_mem (fun ρ => (T ρ).c) (Finset.mem_univ ρ)).mul_right _, fun ρ => (Finset.dvd_prod_of_mem (fun ρ => (R₁ ρ).c) (Finset.mem_univ ρ)).mul_left _⟩
  obtain ⟨Q, Q1, Q2, Q3⟩ := pureTrace_mid e1 e3 e4 e0 (eq_zero_of_isIntegral_of_forall_norm_lt_one oc j) ho h' hl av' T t1 A₁ (fun i V hV => q4 i V fun y => hV (s3 i y))
    (fun io i i' => tendsto_satake_trace_inner_ite h av av' s0 s1 hsq (o2 l ka K C S j sq h hl hsq) (k + 1) A₁ (fun i => (h1 i).1) h2 h3 io
      (fun i => ((rs l ka K C S j sq h hl hsq).2.2.2 _ _ (h1 i).1 io 1 1 le_rfl one_pos).1) i i')
    (fun i => j (c₁ i)) (fun i => by simpa using (h1 i).2) μ m0 m1 d s p d1 d2
    (fun io => lt_of_le_of_lt (by rw [Finset.sum_mul]; gcongr; exact hCb _ _) hs)
    (fun n J => ∑ I : Fin (1 + (s + (s + p))) → Fin N₁, if (fun a => o (.inl (I a))) = J then
      j (exponentialPolynomialValue (Pp I) (n / Finset.univ.lcm fun i => (R₁ (I i)).c)) * ∏ a, (if (R₁ (I a)).c ∣ n then κ (.inl (I a)) ^ n else 0) else 0)
    (fun a J => isIntegralExpSumOnProgression_sum (d := d) (a := a) Finset.univ (fun (I : Fin (1 + (s + (s + p))) → Fin N₁) n => if (fun a => o (.inl (I a))) = J then
      j (exponentialPolynomialValue (Pp I) (n / Finset.univ.lcm fun i => (R₁ (I i)).c)) * ∏ a, (if (R₁ (I a)).c ∣ n then κ (.inl (I a)) ^ n else 0) else 0) fun I => by
      have hact : ∀ ρ k, (R₁ ρ).c ∣ a + d * k ↔ (R₁ ρ).c ∣ a := fun ρ k => (Nat.dvd_add_iff_left ((d3 ρ).mul_right k)).symm
      split_ifs
      · by_cases x : ∀ i, (R₁ (I i)).c ∣ a
        · refine isIntegralExpSumOnProgression_congr (isIntegralExpSumOnProgression_twist j d1 (Finset.lcm_dvd fun i _ => d3 (I i)) (Finset.lcm_dvd (s := Finset.univ) fun i _ => x i) (∏ a, κ (.inl (I a))) _ (p4 I)) fun k _ => ?_
          simp only [hact, x, if_true, Finset.prod_pow]
        · obtain ⟨i, hi⟩ := not_forall.1 x
          exact isIntegralExpSumOnProgression_congr isIntegralExpSumOnProgression_zero fun k _ => by rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (by rwa [hact])), mul_zero]
      · exact isIntegralExpSumOnProgression_zero)
    F ⟨x₁, fun a => (p5 a).1.imp fun _ z => z.1, p6⟩ (fun n hn x x1 x2 x3 => by
      have a1 := g3 n hn x (fun a => XQ_antitone s0 (x1 a)) x2
      simp only [if_true] at a1
      rw [← a1, p7 n hn x (fun a => XQ_antitone s2 (x1 a)) x3]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_eq_single (fun a => o (.inl (I a))) (fun ρ _ y => by rw [if_neg y.symm, zero_mul]) (by simp), if_pos rfl, mul_assoc, ← Finset.prod_mul_distrib]
      simp only [fun a => u1 (I a) n hn _ (x1 a)]) 0
  obtain ⟨n₀, H⟩ := eventually_atTop.1 (Q3.and (m1.and (eventually_ge_atTop 1)))
  have := Q1.fintype
  let e := Fintype.equivFin Q
  have c0 : c ≠ 0 := by rintro rfl; simpa using c1 e0
  choose κ' hκ using fun q : Q => mem_range_of_isAlgebraic_padicAlgCl j q.1.1 (isAlgebraic_of_forall_embedding_norm_eq_one e0 _ fun io => (Q2 _ q.2 io).1)
  choose γ hγ using fun q : Q => mem_range_of_isAlgebraic_padicAlgCl j (q.1.2 / c) (isAlgebraic_of_forall_embedding_norm_eq_one e0 _ fun io => by simp [(Q2 _ q.2 io).2, c1 io])
  have z1 : ∀ q ∈ Q, q.1 ≠ 0 ∧ q.2 ≠ 0 := fun q hq => ⟨fun x => by simpa [x] using (Q2 q hq e0).1, fun x => by simpa [x] using (Q2 q hq e0).2⟩
  choose ρ q r1 r2 r3 using fun n => (H (max n n₀) (le_max_right _ _)).1
  refine ⟨S', M, _, n₀, T, fun i => κ' (e.symm i), fun i => γ (e.symm i), ρ, fun n => e ⟨q n, r1 n⟩, s0, s1, t1, fun i => ⟨fun x => ?_, fun io => ?_⟩, fun n hn => ?_⟩
  · have := hγ (e.symm i)
    rw [show γ (e.symm i) = 0 from x, map_zero] at this
    exact div_ne_zero (z1 _ (e.symm i).2).2 c0 this.symm
  · obtain ⟨f, hf⟩ := oc l j io
    rw [← hf, hκ]; exact (Q2 _ (e.symm i).2 f).1
  · have r2 := r2 n; have r3 := r3 n
    rw [max_eq_left hn] at r2 r3
    refine ⟨by_contra fun x => mul_ne_zero (z1 _ (r1 n)).1 (pow_ne_zero n (z1 _ (r1 n)).2) (by rw [← r2, m0 _ _ _ x]), fun x hx => ?_⟩
    have a1 := (H n hn).2.1 0 x hx
    rw [c2 n (H n hn).2.2 x (XQ_antitone s0 hx), Finset.sum_eq_single (ρ n) (fun ρ' _ y => by rw [r3 ρ' y, zero_mul]) (by simp), r2] at a1
    simp only [Equiv.symm_apply_apply, map_mul, map_pow, hκ, hγ, div_pow]
    field_simp
    linear_combination a1
end PadicSections.G.FunctionFieldLanglands
