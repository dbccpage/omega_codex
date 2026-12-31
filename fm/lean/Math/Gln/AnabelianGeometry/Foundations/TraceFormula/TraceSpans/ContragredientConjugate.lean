import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.TwistedTraces
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DimensionBound
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem fieldCardPow_pos (h : IsAdmissibleCurveCoordinates C ka S) (n : ℕ) : 0 < fieldCardPow C n := by have := one_lt_cast_char_pow h; rw [fieldCardPow]; positivity
theorem exists_card_bound_little_o_fieldCardPow (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (t : ℕ) : ∃ β : ℕ → ℝ, Tendsto (fun n => β n / fieldCardPow C n) atTop (𝓝 0) ∧
    ∀ n, 1 ≤ n → ∀ E ⊆ rationalPointFinset C S n, (E.filter (Prim C n)).card ≤ t * n → (E.card : ℝ) ≤ β n := by
  obtain ⟨c, hc⟩ := av.2.2.2.1
  have hq := one_lt_cast_char_pow h
  refine ⟨fun n => t * n + c * fieldCardPow C n ^ (1 / 2 : ℝ), ?_, fun n hn E e1 e2 => ?_⟩
  · have := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hq).const_mul (t : ℝ)).add (tendsto_abs_mul_rpow_neg_pow_zero c hq one_half_pos)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    have p := fieldCardPow_pos h n
    rw [add_div, mul_div_assoc (c : ℝ), ← Real.rpow_sub_one p.ne', Real.rpow_pow_comm (by linarith), fieldCardPow, Nat.abs_cast]
    norm_num; ring
  · rw [← Finset.card_filter_add_card_filter_not (Prim C n), Nat.cast_add]
    refine add_le_add (by exact_mod_cast e2) (le_trans ?_ ((hc n hn).trans (le_of_eq (by simp [fieldCardPow, pow_mul]))))
    rw [← Set.ncard_coe_finset, Nat.cast_le]
    refine Set.ncard_le_ncard (fun z hz => ?_) ((av.1 n hn).1.subset fun _ x => x.1)
    rw [Finset.mem_coe, Finset.mem_filter] at hz
    exact ⟨(mem_rationalPointFinset av hn).1 (e1 hz.1), hz.2⟩
theorem system_traces_independent_off_few_primitive (ho : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) {N : ℕ} (T : Fin N → Sys C l S) (hT : IsSimplePureDistinctList T) (io : PadicAlgCl l →+* ℂ) (t : ℕ) :
    ∀ᶠ n in atTop, ∀ E ⊆ rationalPointFinset C S n, (E.filter (Prim C n)).card ≤ t * n → ∀ w : Fin N → PadicAlgCl l,
      (∀ y ∈ rationalPointFinset C S n, y ∉ E → ∑ ρ, w ρ * (T ρ).tr n y = 0) → ∀ ρ, (T ρ).c ∣ n → w ρ = 0 := by
  obtain ⟨ε, e1, e2, e3⟩ := exists_system_traces_near_orthonormal ho h hl av T hT io
  obtain ⟨β, b1, b2⟩ := exists_card_bound_little_o_fieldCardPow h av t
  set b : ℝ := ∑ ρ, ((T ρ).d : ℝ)
  have t1 : Tendsto (fun n : ℕ => (ε n + β n * b ^ 2 / fieldCardPow C n) * Fintype.card (Fin N)) atTop (𝓝 0) := by
    have := (e1.add (b1.mul_const (b ^ 2))).mul_const (Fintype.card (Fin N) : ℝ)
    simp only [add_zero, zero_mul] at this
    refine this.congr fun n => by ring
  filter_upwards [t1.eventually_lt_const one_pos, eventually_ge_atTop 1] with n h1 hn E hE' hE w hw ρ hρ
  have hQ := fieldCardPow_pos h n
  have hE := b2 n hn E hE' hE
  have := coeff_eq_zero_of_near_orthonormal_of_vanish_off (rationalPointFinset C S n) E (fun ρ y => io ((T ρ).tr n y)) (fun ρ => if (T ρ).c ∣ n then io (w ρ) else 0) (fieldCardPow C n) (ε n) b hQ (e2 n)
    (fun ρ y hy _ => (norm_trace_le_rank_of_pure av _ (hT.1 ρ).2 io hn ((mem_rationalPointFinset av hn).1 hy)).trans (Finset.single_le_sum (f := fun ρ => ((T ρ).d : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ ρ)))
    (fun ρ ρ' a a' => by convert e3 n hn ρ ρ' (by_contra fun x => a (if_neg x)) (by_contra fun x => a' (if_neg x)))
    (lt_of_le_of_lt (by gcongr) h1) (fun y hy hy' => by
      have := congrArg io (hw y hy hy')
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs with x
      · simp
      · simp [tr_eq_zero_of_not_dvd av _ hn ((mem_rationalPointFinset av hn).1 hy) x]) ρ
  simpa [hρ] using this
theorem satake_trace_inner_asymptotic (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq) {k k'} {A A' : Sat ka K (PadicAlgCl l)}
    (hA : Cusp k sq S A) (hA' : Cusp k' sq S A') (io : PadicAlgCl l →+* ℂ) : ∃ e : ℕ, (¬ A.IsUnramifiedTwist₂ S A' → e = 0) ∧
    (A = A' → 1 ≤ e ∧ (∀ u, (∀ V : P ka K, V.1 ∉ S → A V = A.tw u V) ↔ u ^ e = 1) ∧ ∀ n, ¬ e ∣ n → ∀ z ∈ RationalChartPoints C S n, A.av C n z = 0) ∧
    ((¬ A.IsUnramifiedTwist₂ S A' ∨ A = A') → ∀ ε, 0 < ε → ∀ᶠ n in atTop, (A = A' → e ∣ n) →
      ‖(∑ z ∈ rationalPointFinset C S n, io (A.av C n z) * conj (io (A'.av C n z))) / fieldCardPow C n - e‖ ≤ ε) := by
  have hq := one_lt_cast_char_pow h
  have hr2 := norm_sq_embedding_sqrt_eq_card hsq io
  obtain ⟨e, c, de, hd, a1, a2, a3⟩ := o2 k k' A A' io hA hA'
  refine ⟨e, a1, a2, fun x ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_abs_mul_rpow_neg_pow_zero c hq hd).eventually_le_const hε] with n hn h1 h2
  refine (norm_div_pow_sub_le_of_power_saving hq n _ _ ?_).trans h1
  have := a3 x n hn h2
  rw [← coe_rationalPointFinset av hn, finsum_mem_coe_finset, pow_mul, ← map_pow, hsq, Real.rpow_mul (norm_nonneg _), Real.rpow_mul (norm_nonneg _), Real.rpow_natCast, Real.rpow_two, hr2] at this
  simpa using this
theorem satakeTwist_refl (A : Sat ka K (PadicAlgCl l)) : A.IsUnramifiedTwist₂ S A := ⟨1, fun V _ => by simp [Sat.tw]⟩
theorem eventually_norm_trace_inner_le_of_not_twist (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq) {k k'} {A A' : Sat ka K (PadicAlgCl l)}
    (hA : Cusp k sq S A) (hA' : Cusp k' sq S A') (io : PadicAlgCl l →+* ℂ) (t : ¬ A.IsUnramifiedTwist₂ S A') (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ‖(∑ z ∈ rationalPointFinset C S n, io (A.av C n z) * conj (io (A'.av C n z))) / fieldCardPow C n‖ ≤ ε := by
  obtain ⟨e, a1, -, a3⟩ := satake_trace_inner_asymptotic h av hsq o2 hA hA' io
  filter_upwards [a3 (.inl t) ε hε] with n hn
  simpa [a1 t] using hn (by rintro rfl; exact absurd (satakeTwist_refl _) t)
theorem exists_eventually_abs_mean_norm_sq_sub_le (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq) {k} {A : Sat ka K (PadicAlgCl l)}
    (hA : Cusp k sq S A) (io : PadicAlgCl l →+* ℂ) : ∃ e : ℕ, 1 ≤ e ∧ (∀ u, (∀ V : P ka K, V.1 ∉ S → A V = A.tw u V) ↔ u ^ e = 1) ∧ (∀ n, ¬ e ∣ n → ∀ z ∈ RationalChartPoints C S n, A.av C n z = 0) ∧
    ∀ ε, 0 < ε → ∀ᶠ n in atTop, e ∣ n → |(∑ z ∈ rationalPointFinset C S n, ‖io (A.av C n z)‖ ^ 2) / fieldCardPow C n - e| ≤ ε := by
  obtain ⟨e, -, a2, a3⟩ := satake_trace_inner_asymptotic h av hsq o2 hA hA io
  refine ⟨e, (a2 rfl).1, (a2 rfl).2.1, (a2 rfl).2.2, fun ε hε => (a3 (.inr rfl) ε hε).mono fun n hn x => ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa [Complex.mul_conj'] using hn fun _ => x
theorem exists_bound_coeff_of_trace_eq_sum (ho : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) (av' : PointsAndPlaces l ka C S') (h1 : S ⊆ S') (h2 : S'.Finite) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq)
    {k} {A : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) {N : ℕ} (T : Fin N → Sys C l S') (hT : IsSimplePureDistinctList T) (io : PadicAlgCl l →+* ℂ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ μ : Fin N → PadicAlgCl l, (∀ ρ, ¬ (T ρ).c ∣ n → μ ρ = 0) → (∀ x ∈ RationalChartPoints C S' n, A.av C n x = ∑ ρ, μ ρ * (T ρ).tr n x) → ∀ ρ, ‖io (μ ρ)‖ ≤ M := by
  obtain ⟨e, -, -, a2, a3⟩ := exists_eventually_abs_mean_norm_sq_sub_le h av hsq o2 hA io
  obtain ⟨ε, e1, e2, e3⟩ := exists_system_traces_near_orthonormal ho (admissible_of_subset_of_finite h h1 h2) hl av' T hT io
  refine ⟨2 * (e + 1) + 1, ?_⟩
  filter_upwards [a3 1 one_pos, eventually_ge_atTop 1, (e1.mul_const (Fintype.card (Fin N) : ℝ)).eventually_le_const (u := 1 / 2) (by simp)] with n b1 hn b2 μ m0 b ρ
  have hQ := fieldCardPow_pos h n
  have b3 : (∑ z ∈ rationalPointFinset C S n, ‖io (A.av C n z)‖ ^ 2) / fieldCardPow C n ≤ e + 1 := by
    by_cases x : e ∣ n
    · linarith [(abs_le.1 (b1 x)).2]
    · rw [Finset.sum_eq_zero fun z hz => by simp [a2 n x z ((mem_rationalPointFinset av hn).1 hz)], zero_div]; positivity
  have b4 : (∑ z ∈ rationalPointFinset C S' n, ‖io (A.av C n z)‖ ^ 2) / fieldCardPow C n ≤ e + 1 := by
    refine le_trans ?_ b3
    gcongr
    exact fun z hz => (mem_rationalPointFinset av hn).2 (XQ_antitone h1 ((mem_rationalPointFinset av' hn).1 hz))
  have := abs_sum_norm_sq_div_sub_le_of_near_orthonormal (rationalPointFinset C S' n) (fun ρ y => io ((T ρ).tr n y)) (fun ρ => io (μ ρ)) (fieldCardPow C n) (ε n) (e2 n) fun ρ ρ' x x' => by
    convert e3 n hn ρ ρ' (by_contra fun y => x (by rw [m0 _ y, map_zero])) (by_contra fun y => x' (by rw [m0 _ y, map_zero]))
  rw [Finset.sum_congr rfl (g := fun y => ‖io (A.av C n y)‖ ^ 2) fun y hy => by rw [b y ((mem_rationalPointFinset av' hn).1 hy)]; simp] at this
  have p : 0 ≤ ∑ ρ, ‖io (μ ρ)‖ ^ 2 := by positivity
  have p2 := Finset.single_le_sum (f := fun ρ => ‖io (μ ρ)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ ρ)
  have p3 := mul_le_mul_of_nonneg_right b2 p
  nlinarith [(abs_le.1 this).1, sq_nonneg (‖io (μ ρ)‖ - 1), sq_nonneg ‖io (μ ρ)‖]
theorem card_satake_eq_of_cusp {k} {A : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) {V : P ka K} (hV : V.1 ∉ S) : (A V).card = k := by
  obtain ⟨-, φ, N, -, -, a3⟩ := hA; exact (a3 V hV).2.1
theorem cusp_mono_of_subset {k} {A A' : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) (h1 : S ⊆ S') (e : ∀ V : P ka K, V.1 ∉ S' → A V = A' V) : Cusp k sq S' A' := by
  obtain ⟨a, φ, N, b, c, a3⟩ := hA; exact ⟨a, φ, N, b, c, fun V hV => e V hV ▸ a3 V fun x => hV (h1 x)⟩
theorem satakeTwist_trans {A A' A'' : Sat ka K (PadicAlgCl l)} : A.IsUnramifiedTwist₂ S A' → A'.IsUnramifiedTwist₂ S A'' → A.IsUnramifiedTwist₂ S A'' := by
  rintro ⟨c, hc⟩ ⟨d, hd⟩
  exact ⟨d * c, fun V hV => by rw [hd V hV, Sat.tw, hc V hV]; simp [Sat.tw, mul_pow, mul_assoc]⟩
theorem satakeTwist_symm_of_cusp (h : IsAdmissibleCurveCoordinates C ka S) (cl : CuspidalClosureProperties l ka S sq) {k} {A A' : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A') : A.IsUnramifiedTwist₂ S A' → A'.IsUnramifiedTwist₂ S A := by
  rintro ⟨c, hc⟩
  refine ⟨c⁻¹, fun V hV => ?_⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have a := (((cl k A').1 hA).2.2 V hV).isUnit.ne_zero
    have b := card_satake_eq_of_cusp hA hV
    have d := FunctionFieldLFunctionRoots₂.one_le_place_deg h.2.2.2.1 V
    rw [hc V hV, Sat.tw, zero_pow (by omega)] at a b
    have := hA.1
    simp at a b
    simp [a] at b; omega
  rw [Sat.tw, hc V hV]; simp [Sat.tw, ← mul_assoc, c0]
theorem embedding_trace_inv_eq_conj [Fact C.p.Prime] {j} (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (rs : RankinSelbergProperties₂ l ka C S j sq) {k} {A : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) (io : PadicAlgCl l →+* ℂ)
    {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) : io (A.inv.av C n z) = conj (io (A.av C n z)) := by
  obtain ⟨W, ⟨⟨u, a, b⟩, x, hr, -⟩, -⟩ := ((av.1 n hn).2 z hz).2.2
  have := congrArg (fun M => (M.map (· ^ (n / W.deg))).sum) ((rs.2.1 k A hA W x).2 io)
  rw [av_eq_powerSum h _ _ a W b, av_eq_powerSum h _ _ a W b]
  simpa [psm, Sat.inv, map_multiset_sum] using this.symm
end PadicSections.G.FunctionFieldLanglands
