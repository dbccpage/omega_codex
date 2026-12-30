import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceSpans.ContragredientConjugate
import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceSpans.DualCombination
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem coeff_eq_zero_of_almost_orthogonal (gr : Gram) {ι X : Type} [Fintype ι] (p : ι → Prop) (s t : Finset X) (a : ι → X → ℂ) (Q ε : ℝ) (hQ : 0 < Q) (hε : 0 ≤ ε) (h1 : 4 * Fintype.card ι * ε < 1) (ht : t ⊆ s)
    (h2 : ∀ i, p i → (1 - ε) * Q ≤ ∑ x ∈ s, ‖a i x‖ ^ 2 ∧ ∑ x ∈ s \ t, ‖a i x‖ ^ 2 ≤ ε * Q) (h3 : ∀ i j, p i → p j → i ≠ j → ‖∑ x ∈ s, a i x * conj (a j x)‖ ≤ ε * Q)
    (μ : ι → ℂ) (h4 : ∀ i, ¬ p i → ∀ x ∈ t, μ i * a i x = 0) (h5 : ∀ x ∈ t, ∑ i, μ i * a i x = 0) (i : ι) (hi : p i) : μ i = 0 := by
  let e := Fintype.equivFin {i // p i}
  have := (gr _ X s t (fun i => a (e.symm i)) Q ε hQ hε (lt_of_le_of_lt (by gcongr; exact Fintype.card_subtype_le _) h1) ht (fun i => h2 _ (e.symm i).2)
    fun i j x => h3 _ _ (e.symm i).2 (e.symm j).2 fun y => x (e.symm.injective (Subtype.ext y))).2 fun i => μ (e.symm i)
  rw [Finset.sum_eq_zero (s := t) fun x hx => by
    rw [e.symm.sum_comp fun i => μ i * a i x, ← Finset.sum_subtype (Finset.univ.filter p) (by simp) fun i => μ i * a i x,
      Finset.sum_filter_of_ne fun i _ y => by_contra fun z => y (h4 i z x hx), h5 x hx]; simp] at this
  have p : 0 ≤ ∑ ρ, ‖μ (e.symm ρ)‖ ^ 2 := by positivity
  have z : ∑ ρ, ‖μ (e.symm ρ)‖ ^ 2 = 0 := by nlinarith
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 z (e ⟨i, hi⟩) (Finset.mem_univ _)
variable (C S) in
def hasSmallSquareSumOnSparseSets (io : PadicAlgCl l →+* ℂ) (A : Sat ka K (PadicAlgCl l)) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ E ⊆ rationalPointFinset C S n, (E.filter (Prim C n)).card ≤ 2 * n → ∑ z ∈ E, ‖io (A.av C n z)‖ ^ 2 ≤ ε * fieldCardPow C n
theorem gram_coeff_eq_zero_of_sum_inv_trace_eq_zero [Fact C.p.Prime] {j} (gr : Gram) (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq)
    (cl : CuspidalClosureProperties l ka S sq) (rs : RankinSelbergProperties₂ l ka C S j sq) {k} {ι : Type} [Fintype ι] (A : ι → Sat ka K (PadicAlgCl l)) (hA : ∀ i, Cusp k sq S (A i)) (i₀ : ι)
    (h0 : ∀ i, (A i₀).IsUnramifiedTwist₂ S (A i) → i = i₀) (io : PadicAlgCl l →+* ℂ) (F : Filter ℕ) (hF : F ≤ atTop) (sm : ∀ i ε, 0 < ε → ∀ᶠ n in F, hasSmallSquareSumOnSparseSets C S io (A i) ε n) :
    ∀ᶠ n in F, (∀ z ∈ RationalChartPoints C S n, (A i₀).av C n z = 0) ∨ ∀ E ⊆ rationalPointFinset C S n, (E.filter (Prim C n)).card ≤ 2 * n → ∀ w : ι → PadicAlgCl l,
      (∀ y ∈ rationalPointFinset C S n \ E, ∑ i, w i * (A i).inv.av C n y = 0) → w i₀ = 0 := by
  obtain ⟨r, r1, r2⟩ : ∃ r : ι → ι, (∀ i, (A (r i)).IsUnramifiedTwist₂ S (A i)) ∧ ∀ i i', (A i).IsUnramifiedTwist₂ S (A i') → r i = r i' := by
    let s : Setoid ι := ⟨fun i i' => (A i).IsUnramifiedTwist₂ S (A i'), fun i => satakeTwist_refl _, fun x => satakeTwist_symm_of_cusp h cl (hA _) x, satakeTwist_trans⟩
    exact ⟨fun i => (Quotient.mk s i).out, fun i => Quotient.mk_out (s := s) i, fun i i' x => congrArg Quotient.out (Quotient.sound (s := s) x)⟩
  choose c c1 c2 using fun i => exists_trace_eq_pow_mul_trace_of_twist h av cl (hA _) (hA _) (r1 i)
  choose e e1 _ e2 e3 using fun i => exists_eventually_abs_mean_norm_sq_sub_le h av hsq o2 (hA i) io
  obtain ⟨ε, hε, h1⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * Fintype.card ι * ε < 1 := ⟨1 / (4 * Fintype.card ι + 1), by positivity, by rw [mul_one_div, div_lt_one (by positivity)]; simp⟩
  have cr : ∀ᶠ n in atTop, ∀ i i', ¬ (A i).IsUnramifiedTwist₂ S (A i') → ‖(∑ z ∈ rationalPointFinset C S n, io ((A i).av C n z) * conj (io ((A i').av C n z))) / fieldCardPow C n‖ ≤ ε :=
    eventually_all.2 fun i => eventually_all.2 fun i' => eventually_imp_distrib_left.2 fun t => eventually_norm_trace_inner_le_of_not_twist h av hsq o2 (hA i) (hA i') io t ε hε
  filter_upwards [hF cr, hF (eventually_all.2 fun i => e3 i ε hε), eventually_all.2 fun i => sm i ε hε, hF (eventually_ge_atTop 1)] with n a1 a2 a3 hn
  by_cases x : e i₀ ∣ n
  swap; · exact .inl (e2 i₀ n x)
  refine .inr fun E hE hE' w hw => ?_
  have hQ := fieldCardPow_pos h n
  have r0 : r i₀ = i₀ := h0 _ (satakeTwist_symm_of_cusp h cl (hA _) (r1 i₀))
  have hY : ∀ y ∈ rationalPointFinset C S n \ E, y ∈ RationalChartPoints C S n := fun y hy => (mem_rationalPointFinset av hn).1 (Finset.mem_sdiff.1 hy).1
  have := coeff_eq_zero_of_almost_orthogonal gr (fun i => r i = i ∧ e i ∣ n) (rationalPointFinset C S n) (rationalPointFinset C S n \ E) (fun i z => io ((A i).av C n z)) _ ε hQ hε.le h1 Finset.sdiff_subset
    (fun i hi => ⟨by
      have := (abs_le.1 (a2 i hi.2)).1
      have b : (1 : ℝ) ≤ e i := by exact_mod_cast e1 i
      rw [← le_div_iff₀ hQ]; linarith, by
      convert a3 i E hE hE'
      convert Finset.sdiff_sdiff_eq_self hE⟩)
    (fun i i' hi hi' y => by
      have := a1 i i' fun t => y (by rw [← hi.1, r2 _ _ t, hi'.1])
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hQ.le, div_le_iff₀ hQ] at this)
    (fun i => ∑ i' with r i' = i, conj (io (w i')) * io (c i') ^ n)
    (fun i hi y hy => by
      by_cases z : e i ∣ n
      · rw [Finset.sum_eq_zero, zero_mul]
        intro i' hi'
        obtain rfl := (Finset.mem_filter.1 hi').2
        exact absurd ⟨r2 _ _ (r1 _), z⟩ hi
      · simp [e2 i n z y (hY y hy)])
    (fun y hy => by
      have := congrArg (fun u => conj (io u)) (hw y hy)
      simp only [map_sum, map_mul, map_zero, fun i => embedding_trace_inv_eq_conj h av rs (hA i) io hn (hY y hy), Complex.conj_conj] at this
      rw [← this, ← Finset.sum_fiberwise Finset.univ r fun i => conj (io (w i)) * io ((A i).av C n y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i' hi' => ?_
      obtain rfl := (Finset.mem_filter.1 hi').2
      rw [c2 i' n hn y (hY y hy), map_mul, map_pow, mul_assoc]) i₀ ⟨r0, x⟩
  rw [Finset.sum_eq_single_of_mem i₀ (by simp [r0]) fun i hi y => absurd (h0 i (by rw [← show r i = i₀ from (Finset.mem_filter.1 hi).2]; exact r1 i)) y] at this
  have c0 : c i₀ ≠ 0 := fun z => by simpa [z] using c1 i₀ io
  simpa [c0] using this
theorem eventually_prime_hasSmallSquareSumOnSparseSets [Fact C.p.Prime] {j} (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (rs : RankinSelbergProperties₂ l ka C S j sq) {k} {A : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A)
    (io : PadicAlgCl l →+* ℂ) (n₀ : ℕ) (h0 : 1 ≤ n₀) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ e in atTop ⊓ 𝓟 {e : ℕ | e.Prime}, hasSmallSquareSumOnSparseSets C S io A ε (n₀ * e) := by
  obtain ⟨e₀, H⟩ := (rs.2.2.2 k A hA io n₀ (ε / 3) h0 (by positivity)).2
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop e₀] with e he hp E hE hE'
  obtain ⟨a, b⟩ := H e hp he
  have hn : 1 ≤ n₀ * e := Nat.mul_pos h0 hp.pos
  generalize n₀ * e = n at *
  rw [pow_mul, norm_sq_embedding_sqrt_eq_card hsq] at a b
  rw [← Finset.sum_filter_add_sum_filter_not E (Prim C n)]
  have a' : ∑ z ∈ E with ¬ Prim C n z, ‖io (A.av C n z)‖ ^ 2 ≤ ε / 3 * fieldCardPow C n := by
    refine le_trans ?_ a
    rw [show {z ∈ RationalChartPoints C S n | ¬ Prim C n z} = ↑((rationalPointFinset C S n).filter fun z => ¬ Prim C n z) by ext; simp [mem_rationalPointFinset av hn], finsum_mem_coe_finset]
    gcongr
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have b' := Finset.sum_le_card_nsmul (E.filter (Prim C n)) (fun z => ‖io (A.av C n z)‖ ^ 2) (ε / 3 * fieldCardPow C n / n) fun z hz => by
    rw [Finset.mem_filter] at hz
    have := b z ((mem_rationalPointFinset av hn).1 (hE hz.1))
    rw [if_pos hz.2] at this
    rwa [le_div_iff₀ n0, mul_comm]
  have : 0 ≤ fieldCardPow C n := by unfold fieldCardPow; positivity
  have b2 : (E.filter (Prim C n)).card • (ε / 3 * fieldCardPow C n / n) ≤ (2 * n : ℕ) * (ε / 3 * fieldCardPow C n / n) := by rw [nsmul_eq_mul]; gcongr
  have : ((2 * n : ℕ) : ℝ) * (ε / 3 * fieldCardPow C n / n) = 2 * (ε / 3 * fieldCardPow C n) := by push_cast; field_simp
  linarith
theorem tendsto_sum_norm_mul_norm_div_fieldCardPow_zero [Fact C.p.Prime] {j} (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (rs : RankinSelbergProperties₂ l ka C S j sq) (h2 : S'.Finite)
    (io : PadicAlgCl l →+* ℂ) : ∃ Z : Finset (ClosureCoordinateTuple C), (∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, z ∉ RationalChartPoints C S' n → z ∈ Z) ∧ ∀ k k' (A A' : Sat ka K (PadicAlgCl l)), Cusp k sq S A → Cusp k' sq S A' →
      Tendsto (fun n => (∑ z ∈ Z, ‖io (A.av C n z)‖ * ‖io (A'.av C n z)‖) / fieldCardPow C n) atTop (𝓝 0) := by
  obtain ⟨Z, z1, z2⟩ := exists_finset_rationalChartPoints_sdiff_subset (S' := S') h av h2
  have hq := one_lt_cast_char_pow h
  have hr2 := norm_sq_embedding_sqrt_eq_card hsq io
  have hr : 1 < ‖io sq‖ := by nlinarith [norm_nonneg (io sq)]
  have t2 : ∀ k (A : Sat ka K (PadicAlgCl l)), Cusp k sq S A → ∀ z ∈ Z, Tendsto (fun n => ‖io (A.av C n z)‖ / ‖io sq‖ ^ n) atTop (𝓝 0) := by
    intro k A hA z hz
    obtain ⟨V, s, a, b, c, d⟩ := z1 z hz
    simp only [av_eq_powerSum h A _ a V b]
    exact tendsto_norm_powerSum_div_pow_zero hr _ io _ d ((rs.2.2.2 k A hA io 1 1 le_rfl one_pos).1 V c)
  refine ⟨Z, z2, fun k k' A A' a a' => ?_⟩
  have := tendsto_finsetSum Z fun z hz => (t2 _ _ a z hz).mul (t2 _ _ a' z hz)
  simp only [mul_zero, Finset.sum_const_zero] at this
  refine this.congr fun n => ?_
  rw [Finset.sum_div, fieldCardPow, ← hr2]
  exact Finset.sum_congr rfl fun z _ => by ring
theorem eventually_hasSmallSquareSumOnSparseSets_of_norm_eq_one [Fact C.p.Prime] {j} (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (rs : RankinSelbergProperties₂ l ka C S j sq) {k} {A : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A)
    (io : PadicAlgCl l →+* ℂ) (h2 : S'.Finite) (hu : ∀ V : P ka K, V.1 ∉ S' → ∀ a ∈ A V, ‖io a‖ = 1) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, hasSmallSquareSumOnSparseSets C S io A ε n := by
  obtain ⟨Z, z1, z2⟩ := tendsto_sum_norm_mul_norm_div_fieldCardPow_zero h av hsq rs h2 io
  obtain ⟨β, b1, b2⟩ := exists_card_bound_little_o_fieldCardPow h av 2
  filter_upwards [((z2 _ _ _ _ hA hA).add (b1.mul_const ((k : ℝ) ^ 2))).eventually_le_const (u := ε) (by simpa), eventually_ge_atTop 1] with n a hn E hE hE'
  rw [← div_le_iff₀ (fieldCardPow_pos h n)]
  refine le_trans ?_ a
  have := fieldCardPow_pos h n
  rw [div_mul_eq_mul_div, ← add_div, ← Finset.sum_inter_add_sum_sdiff E Z]
  simp only [← pow_two]
  gcongr
  · exact Finset.inter_subset_right
  refine (Finset.sum_le_card_nsmul _ _ ((k : ℝ) ^ 2) fun z hz => ?_).trans ?_
  · rw [Finset.mem_sdiff] at hz
    have hz1 := (mem_rationalPointFinset av hn).1 (hE hz.1)
    obtain ⟨⟨s, c, d⟩, -⟩ : z ∈ RationalChartPoints C S' n := by_contra fun x => hz.2 (z1 n hn z hz1 x)
    obtain ⟨W, ⟨⟨u, a, b⟩, x, -⟩, -⟩ := ((av.1 n hn).2 z hz1).2.2
    gcongr
    rw [av_eq_powerSum h _ _ a W b, psm, map_multiset_sum, ← card_satake_eq_of_cusp hA x]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp))
    simp only [Multiset.map_map, Multiset.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    simp [hu W (by rwa [← b, below_eq_of_liesOver h a c]) y hy]
  · rw [nsmul_eq_mul]
    gcongr
    exact le_trans (by gcongr; exact Finset.sdiff_subset) (b2 n hn E hE hE')
end PadicSections.G.FunctionFieldLanglands
