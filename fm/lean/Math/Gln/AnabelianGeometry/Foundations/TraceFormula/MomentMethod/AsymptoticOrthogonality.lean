import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.GoodPoints
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
variable (C S) in
def rationalPointFinset (n : ℕ) : Finset (ClosureCoordinateTuple C) := if h : (RationalChartPoints C S n).Finite then h.toFinset else ∅
variable (C) in
def fieldCardPow (n : ℕ) : ℝ := ((C.p ^ C.f : ℕ) : ℝ) ^ n
theorem coe_rationalPointFinset (av : PointsAndPlaces l ka C S) {n : ℕ} (hn : 1 ≤ n) : (rationalPointFinset C S n : Set (ClosureCoordinateTuple C)) = RationalChartPoints C S n := by
  simp [rationalPointFinset, (av.1 n hn).1]
theorem mem_rationalPointFinset (av : PointsAndPlaces l ka C S) {n : ℕ} (hn : 1 ≤ n) {z} : z ∈ rationalPointFinset C S n ↔ z ∈ RationalChartPoints C S n := by
  rw [← coe_rationalPointFinset av hn]; rfl
theorem one_lt_cast_char_pow (h : IsAdmissibleCurveCoordinates C ka S) : (1 : ℝ) < ((C.p ^ C.f : ℕ) : ℝ) := by
  have := h.2.2.1
  rw [← h.2.1]; exact_mod_cast Finite.one_lt_card
theorem norm_div_pow_sub_le_of_power_saving {q c de : ℝ} (hq : 1 < q) (n : ℕ) (x δ : ℂ) (h : ‖x - δ * ((q ^ n : ℝ) : ℂ)‖ ≤ c * (q ^ n) ^ (1 - de)) :
    ‖x / ((q ^ n : ℝ) : ℂ) - δ‖ ≤ |c| * (q ^ (-de)) ^ n := by
  have q0 : 0 < q := by linarith
  have p : 0 < q ^ n := by positivity
  have p' : ((q ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [div_sub' p', norm_div, Complex.norm_real, Real.norm_of_nonneg p.le, div_le_iff₀ p, mul_comm _ δ]
  refine h.trans ?_
  rw [Real.rpow_pow_comm q0.le, sub_eq_add_neg, Real.rpow_add p, Real.rpow_one, mul_assoc, mul_comm (q ^ n)]
  gcongr; exact le_abs_self _
theorem tendsto_abs_mul_rpow_neg_pow_zero {q de : ℝ} (c : ℝ) (hq : 1 < q) (hd : 0 < de) : Tendsto (fun n : ℕ => |c| * (q ^ (-de)) ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by linarith) _) (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hd))).const_mul |c|
theorem exists_system_traces_near_orthonormal (ho : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) {N : ℕ} (R : Fin N → Sys C l S) (hR : IsSimplePureDistinctList R) (io : PadicAlgCl l →+* ℂ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧ ∀ n, 1 ≤ n → ∀ i i', (R i).c ∣ n → (R i').c ∣ n →
      ‖(∑ z ∈ rationalPointFinset C S n, io ((R i).tr n z) * conj (io ((R i').tr n z))) / fieldCardPow C n - if i = i' then 1 else 0‖ ≤ ε n := by
  obtain ⟨c, de, hd, H⟩ := ho l ka K C S N R io h hl hR
  have hq := one_lt_cast_char_pow h
  refine ⟨_, tendsto_abs_mul_rpow_neg_pow_zero c hq hd, fun n => by positivity, fun n hn i i' a b => norm_div_pow_sub_le_of_power_saving hq n _ _ ?_⟩
  have := H n hn i i' a b
  rw [← coe_rationalPointFinset av hn, finsum_mem_coe_finset] at this
  simpa [pow_mul] using this
theorem norm_sq_embedding_sqrt_eq_card (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (io : PadicAlgCl l →+* ℂ) : ‖io sq‖ ^ 2 = ((C.p ^ C.f : ℕ) : ℝ) := by
  rw [← norm_pow, ← map_pow, hsq, map_natCast, Complex.norm_natCast]
theorem tendsto_norm_powerSum_div_pow_zero {r : ℝ} (hr : 1 < r) (B : Multiset (PadicAlgCl l)) (io : PadicAlgCl l →+* ℂ) (d : ℕ) (hd : d ≠ 0) (hB : ∀ a ∈ B, ‖io a‖ < r ^ d) :
    Tendsto (fun n => ‖io (psm B (n / d))‖ / r ^ n) atTop (𝓝 0) := by
  have r0 : 0 < r := by linarith
  induction B using Multiset.induction_on with
  | empty => simp [psm]
  | cons a B ih =>
    have h1 := ih fun b hb => hB b (Multiset.mem_cons_of_mem hb)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ‖io a‖ / r ^ d) (by positivity)
      ((div_lt_one (by positivity)).2 (hB a (Multiset.mem_cons_self _ _)))).comp (Nat.tendsto_div_const_atTop hd)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa using h2.add h1)
    simp only [psm, Multiset.map_cons, Multiset.sum_cons, map_add, map_pow]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_div, div_pow, norm_pow, ← pow_mul]
    gcongr
    exacts [hr.le, Nat.mul_div_le _ _]
theorem exists_finset_rationalChartPoints_sdiff_subset (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (h2 : S'.Finite) : ∃ Z : Finset (ClosureCoordinateTuple C),
    (∀ z ∈ Z, ∃ (V : P ka K) (s : _), ValuationLiesOverPoint C s z ∧ below s = V.1 ∧ V.1 ∉ S ∧ V.deg ≠ 0) ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, z ∉ RationalChartPoints C S' n → z ∈ Z := by
  have f1 : {V : P ka K | V.1 ∈ S' ∧ V.deg ≠ 0}.Finite := (h2.preimage Subtype.val_injective.injOn).subset fun V hV => hV.1
  have f2 := f1.biUnion (t := fun V => RationalChartPoints C S V.deg) fun V hV => (av.1 _ (Nat.pos_of_ne_zero hV.2)).1
  refine ⟨f2.toFinset, fun z hz => ?_, fun n hn z hz hz' => ?_⟩
  · simp only [Set.Finite.mem_toFinset, Set.mem_iUnion] at hz
    obtain ⟨V, hV, hz⟩ := hz
    obtain ⟨W, ⟨⟨s, a, b⟩, c, d, -⟩, -⟩ := ((av.1 _ (Nat.pos_of_ne_zero hV.2)).2 z hz).2.2
    exact ⟨W, s, a, b, c, ne_zero_of_dvd_ne_zero hV.2 d⟩
  · simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
    obtain ⟨V, ⟨⟨s, a, b⟩, c, d, -⟩, -⟩ := ((av.1 n hn).2 z hz).2.2
    have d0 : V.deg ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) d
    refine ⟨V, ⟨by_contra fun hV => hz' ⟨⟨s, a, b ▸ hV⟩, hz.2⟩, d0⟩, ?_⟩
    obtain ⟨z₀, h0, s₀, a₀, b₀⟩ := av.2.1 V c
    obtain ⟨m, rfl⟩ := d
    have h1 := ((av.1 _ (Nat.pos_of_ne_zero d0)).2 z₀ h0).2.1 m
    obtain ⟨W, ⟨⟨s₁, a₁, b₁⟩, -, -, -, e⟩, -⟩ := ((av.1 _ hn).2 z₀ h1).2.2
    have := (e z hz).1 ⟨s, a, by rw [b, ← b₀, ← b₁]; exact below_eq_of_liesOver h a₀ a₁⟩
    simp only [Apart, not_forall, not_not] at this
    obtain ⟨k, rfl⟩ := this
    refine ⟨hz.1, fun i => ?_⟩
    have := congrFun ((frobeniusTwist_frobeniusTwist V.deg k z₀).trans (by rw [add_comm, ← frobeniusTwist_frobeniusTwist]; congr 1; simpa using frobeniusTwist_mul_eq_self_of_mem_rationalChartPoints h0 1 : _ = th C k z₀)) i
    exact this
theorem tendsto_satake_trace_inner_ite (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (av' : PointsAndPlaces l ka C S') (h1 : S ⊆ S') (h2 : S'.Finite) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l))
    (o2 : CuspFormOrthogonality l ka C S sq) {η : Type} (k : ℕ) (A : η → Sat ka K (PadicAlgCl l)) (hA : ∀ i, Cusp k sq S (A i)) (ht : ∀ i i', (A i).IsUnramifiedTwist₂ S (A i') → i = i')
    (hs : ∀ i c, (∀ V : P ka K, V.1 ∉ S → A i V = (A i).tw c V) → c = 1) (io : PadicAlgCl l →+* ℂ)
    (hb : ∀ i (V : P ka K), V.1 ∉ S → ∀ a ∈ A i V, ‖io a‖ < ‖io sq‖ ^ V.deg) (i i' : η) :
    Tendsto (fun n => (∑ z ∈ rationalPointFinset C S' n, io ((A i).av C n z) * conj (io ((A i').av C n z))) / fieldCardPow C n) atTop (𝓝 (if i = i' then 1 else 0)) := by
  have hq := one_lt_cast_char_pow h
  have hr2 := norm_sq_embedding_sqrt_eq_card hsq io
  have hr : 1 < ‖io sq‖ := by nlinarith [norm_nonneg (io sq)]
  obtain ⟨e, c, de, hd, a1, a2, a3⟩ := o2 k k (A i) (A i') io (hA i) (hA i')
  have he : e = if i = i' then 1 else 0 := by
    split_ifs with hi
    · subst hi
      obtain ⟨b1, b2, -⟩ := a2 rfl
      have : NeZero e := ⟨by omega⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) e
      rw [hs i ζ ((b2 ζ).2 hζ.pow_eq_one)] at hζ
      exact hζ.unique IsPrimitiveRoot.one
    · exact a1 fun t => hi (ht _ _ t)
  have t1 : Tendsto (fun n => (∑ z ∈ rationalPointFinset C S n, io ((A i).av C n z) * conj (io ((A i').av C n z))) / fieldCardPow C n) atTop (𝓝 (if i = i' then 1 else 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_abs_mul_rpow_neg_pow_zero c hq hd)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine norm_div_pow_sub_le_of_power_saving hq n _ _ ?_
    have := a3 (by by_cases hi : i = i'; exacts [.inr (by rw [hi]), .inl fun t => hi (ht _ _ t)]) n hn (fun x => by
      have := (a2 x).1
      split_ifs at he <;> simp_all)
    rw [← coe_rationalPointFinset av hn, finsum_mem_coe_finset, pow_mul, ← map_pow, hsq, Real.rpow_mul (norm_nonneg _), Real.rpow_mul (norm_nonneg _), Real.rpow_natCast, Real.rpow_two, hr2, he] at this
    simpa using this
  obtain ⟨Z, z1, z2⟩ := exists_finset_rationalChartPoints_sdiff_subset (S' := S') h av h2
  have t2 : ∀ i, ∀ z ∈ Z, Tendsto (fun n => ‖io ((A i).av C n z)‖ / ‖io sq‖ ^ n) atTop (𝓝 0) := by
    intro i z hz
    obtain ⟨V, s, a, b, c, d⟩ := z1 z hz
    simp only [av_eq_powerSum h (A i) _ a V b]
    exact tendsto_norm_powerSum_div_pow_zero hr _ io _ d (hb i V c)
  have t3 : Tendsto (fun n => (∑ z ∈ rationalPointFinset C S n \ rationalPointFinset C S' n, io ((A i).av C n z) * conj (io ((A i').av C n z))) / fieldCardPow C n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_finsetSum Z fun z hz => (t2 i z hz).mul (t2 i' z hz))
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (t := Z) (fun z hz => ?_) fun _ _ _ => norm_nonneg _).trans (Finset.sum_le_sum fun z _ => le_of_eq ?_))
    · rw [Finset.mem_sdiff, mem_rationalPointFinset av hn, mem_rationalPointFinset av' hn] at hz
      exact z2 n hn z hz.1 hz.2
    · rw [fieldCardPow, ← hr2]; simp; ring
  have := t1.sub t3
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Finset.sum_sdiff_eq_sub fun z hz => (mem_rationalPointFinset av hn).2 (XQ_antitone h1 ((mem_rationalPointFinset av' hn).1 hz))]
  ring
end PadicSections.G.FunctionFieldLanglands
