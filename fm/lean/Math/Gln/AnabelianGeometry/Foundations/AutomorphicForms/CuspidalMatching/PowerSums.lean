import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.ConjugateConstituents
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands.CuspidalMatchingPowerSums
open HE HR DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent ConjugateConstituents
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
def ps (M : Multiset ℂˣ) (n : ℕ) : ℂ := (M.map fun x : ℂˣ => x.val ^ n).sum
theorem cnt (e3 : E3) (M M' : Multiset ℂˣ) (H : Tendsto (fun n => ps M n - ps M' n) atTop (𝓝 0)) : M.count 1 = M'.count 1 := by
  have a : ∀ M : Multiset ℂˣ, ∃ f : ℂˣ →₀ ℂ, f 1 = M.count 1 ∧ ∀ n, ev f n = ps M n := fun M => by
    induction M using Multiset.induction_on with
    | empty => exact ⟨0, by simp, by simp [ev, ps]⟩
    | cons x M ih =>
      obtain ⟨f, a, b⟩ := ih
      refine ⟨Finsupp.single x 1 + f, by simp [a, Finsupp.single_apply, Multiset.count_cons, add_comm, eq_comm], fun n => ?_⟩
      rw [ev, Finsupp.sum_add_index' (by simp) (by simp [add_mul]), ← ev, ← ev, b]; simp [ps, ev]
  obtain ⟨f, a1, a2⟩ := a M
  obtain ⟨g, b1, b2⟩ := a M'
  by_contra x
  have y : (f - g) 1 ≠ 0 := by rw [Finsupp.sub_apply, a1, b1, sub_ne_zero]; exact_mod_cast x
  have p := norm_pos_iff.2 y
  obtain ⟨n₀, G⟩ := eventually_atTop.1 ((tendsto_zero_iff_norm_tendsto_zero.1 H).eventually_le_const (half_pos p))
  have := (e3 (f - g) _ n₀ (fun n hn => by
    rw [ev, Finsupp.sum_sub_index (by simp [sub_mul]), ← ev, ← ev, a2, b2]; exact G n hn) 1 (Finsupp.mem_support_iff.2 y)).2 (by simp)
  linarith
theorem mu {e : ℕ} (he : 1 ≤ e) : ∃ M : Multiset ℂˣ, M.count 1 = 1 ∧ ∀ n, ps M n = if e ∣ n then (e : ℂ) else 0 := by
  have w := Complex.isPrimitiveRoot_exp e (by omega)
  obtain ⟨u, hu⟩ := w.isUnit (by omega)
  rw [← hu] at w
  have w' := IsPrimitiveRoot.coe_units_iff.1 w
  refine ⟨(Finset.range e).val.map (u ^ ·), Multiset.count_eq_one_of_mem ((Finset.range e).nodup.map_on w'.injOn_pow) (Multiset.mem_map.2 ⟨0, Finset.mem_range.2 he, by simp⟩), fun n => ?_⟩
  rw [← geo w, ps, Multiset.map_map]; simp [Finset.sum]
theorem ps_map (M : Multiset ℂˣ) (x : ℂˣ) (n) : ps (M.map (x * ·)) n = x ^ n * ps M n := by simp [ps, mul_pow, Multiset.sum_map_mul_left]
theorem ps_sum {ι : Type} (s : Finset ι) (M : ι → Multiset ℂˣ) (n) : ps (∑ i ∈ s, M i) n = ∑ i ∈ s, ps (M i) n := by
  simp only [ps]; rw [← Multiset.coe_mapAddMonoidHom, ← Multiset.coe_sumAddMonoidHom, map_sum, map_sum]
theorem pair (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq) (cl : CuspidalClosureProperties l ka S sq) (ex : ∃ V : P ka K, V.1 ∉ S)
    {k k'} {A A' : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) (hA' : Cusp k' sq S A') (io : PadicAlgCl l →+* ℂ) : ∃ M : Multiset ℂˣ, (A = A' → 1 ∈ M) ∧
      Tendsto (fun n => (∑ z ∈ rationalPointFinset C S n, io (A.av C n z) * conj (io (A'.av C n z))) / fieldCardPow C n - ps M n) atTop (𝓝 0) := by
  obtain ⟨e, -, a2, a3⟩ := satake_trace_inner_asymptotic h av hsq o2 hA hA io
  obtain ⟨M, m1, m2⟩ := mu (a2 rfl).1
  have s : Tendsto (fun n => (∑ z ∈ rationalPointFinset C S n, io (A.av C n z) * conj (io (A.av C n z))) / fieldCardPow C n - ps M n) atTop (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [a3 (.inr rfl) _ (half_pos hε), eventually_ge_atTop 1] with n b hn
    rw [m2]; split_ifs with x
    · exact (b fun _ => x).trans_lt (half_lt_self hε)
    · rw [Finset.sum_eq_zero fun z hz => by rw [(a2 rfl).2.2 n x z ((mem_rationalPointFinset av hn).1 hz)]; simp]; simpa
  by_cases q : A = A'
  · exact ⟨M, fun _ => Multiset.count_pos.1 (by omega), q ▸ s⟩
  by_cases t : A.IsUnramifiedTwist₂ S A'
  · obtain rfl : k = k' := by
      obtain ⟨V, hV⟩ := ex; obtain ⟨c, hc⟩ := t
      rw [← card_satake_eq_of_cusp hA hV, ← card_satake_eq_of_cusp hA' hV, hc V hV]; simp [Sat.tw]
    obtain ⟨c, c1, c2⟩ := exists_trace_eq_pow_mul_trace_of_twist h av cl hA hA' t
    refine ⟨M.map (Units.mk0 (conj (io c)) (norm_pos_iff.1 (by simp [c1 io])) * ·), fun x => (q x).elim, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero] at s ⊢
    refine s.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    rw [Finset.sum_congr rfl (g := fun z => conj (io c) ^ n * (io (A.av C n z) * conj (io (A.av C n z)))) fun z hz => by
      rw [c2 n hn z ((mem_rationalPointFinset av hn).1 hz)]; simp; ring, ← Finset.mul_sum, ps_map, mul_div_assoc, Units.val_mk0, ← mul_sub]
    simp [c1 io]
  · exact ⟨0, fun x => (q x).elim, NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => (eventually_norm_trace_inner_le_of_not_twist h av hsq o2 hA hA' io t _ (half_pos hε)).mono fun n hn => by
      simpa [ps] using hn.trans_lt (half_lt_self hε)⟩
theorem pure_of_norm_eigenvalues_eq_one_of_dvd (av : PointsAndPlaces l ka C S) (W : Sys C l S) {c : ℕ} (hc : 1 ≤ c) (H : ∀ (io : PadicAlgCl l →+* ℂ) n, 1 ≤ n → W.c ∣ n → c ∣ n → ∀ z ∈ RationalChartPoints C S n, ∀ a ∈ W.ev n z, ‖io a‖ = 1) : W.Pure := by
  refine pure_of_forall_norm_ev_eq_one _ fun io n hn z hz a ha => ?_
  by_cases d : W.c ∣ n
  · refine norm_eq_one_of_norm_pow_eq_one hc ?_
    rw [← map_pow]
    refine H io _ (Nat.mul_pos hn hc) (d.mul_right _) (dvd_mul_left _ _) z (((av.1 _ hn).2 z hz).2.1 c) _ ?_
    rw [(((av.2.2.2.2 W).1 _ hn z hz).1 d).2.2.2 _ hc]; exact Multiset.mem_map_of_mem _ ha
  · simp [((av.2.2.2.2 W).1 _ hn z hz).2 d] at ha
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S)
include h av
theorem pure {W T R : Sys C l S} (I : HasInducedTraces W T) (f : HasFiniteDeterminant₂ W) (hT : T.Simple) (hR : R.Simple ∧ R.Pure) (e : T.GeoEq R) : T.Pure ∧ W.Pure := by
  obtain ⟨κ, hκ⟩ := Merging₂.two h _ _ hT hR.1 e
  obtain ⟨M, m1, m2⟩ := fd1 f
  have p : T.Pure := pure_of_norm_eigenvalues_eq_one_of_dvd av T R.hc fun io n hn d d' z hz a ha => by
    have k1 : ‖io (κ ^ n)‖ = 1 := by
      have := congrArg (fun x => ‖io x‖) (m2 n z)
      simp only [map_pow, map_one, norm_one] at this
      have := norm_eq_one_of_norm_pow_eq_one m1 this
      rw [in_ev av I hn d hz, Multiset.prod_sum, map_prod, norm_prod, Finset.prod_congr rfl (g := fun _ => ‖io (κ ^ n)‖ ^ R.d) fun i _ => by
        have hz' := frobeniusTwist_mem_rationalChartPoints av hn hz i
        have a2 : ‖io (R.ev n (th C i z)).prod‖ = 1 := Multiset.prod_induction (fun x => ‖io x‖ = 1) _ (fun a b x y => by simp [x, y]) (by simp) (hR.2 io _ _ hz')
        rw [hκ n hn d d' _ hz', Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', (((av.2.2.2.2 _).1 _ hn _ hz').1 d').1, map_mul, norm_mul, a2, mul_one, map_pow, norm_pow],
        Finset.prod_const, Finset.card_range, ← pow_mul, ← norm_pow] at this
      exact norm_eq_one_of_norm_pow_eq_one (Nat.mul_pos hR.1.1 T.hc) this
    rw [hκ n hn d d' z hz] at ha
    obtain ⟨t, t1, rfl⟩ := Multiset.mem_map.1 ha
    rw [map_mul, norm_mul, k1, hR.2 io n z hz t t1, mul_one]
  refine ⟨p, pure_of_norm_eigenvalues_eq_one_of_dvd av W T.hc fun io n hn _ d z hz a ha => ?_⟩
  rw [in_ev av I hn d hz] at ha
  obtain ⟨i, -, t⟩ := Multiset.mem_sum.1 ha
  exact p io n _ (frobeniusTwist_mem_rationalChartPoints av hn hz i) a t
theorem mass (ho : OrthogonalityOnCurve) (hl : l ≠ C.p) {W T : Sys C l S} (I : HasInducedTraces W T) (hT : T.Simple) (p : T.Pure) {F} (hF : HasDegreeOnConstants C F 1) (m : HasMinimalFieldOfDefinition h F T) (io : PadicAlgCl l →+* ℂ) :
    Tendsto (fun n => ((∑ z ∈ rationalPointFinset C S n, ‖io (W.tr n z)‖ ^ 2 : ℝ) : ℂ) / fieldCardPow C n - if T.c ∣ n then (T.c : ℂ) else 0) atTop (𝓝 0) := by
  obtain ⟨δ, e1, e2, e3⟩ := exists_system_traces_near_orthonormal ho h hl av (fun a : Fin T.c => cj T (F ^ (a : ℕ))) ⟨fun a => ⟨simple_cj h hT _, pure_of_forall_norm_ev_eq_one _ fun io n hn z hz => by
    rw [conjugate_eigenvalues_eq h T hF _ hn hz]; exact p io n _ (frobeniusTwist_mem_rationalChartPoints av hn hz _)⟩, conjugate_pow_inj_of_hasMinimalFieldOfDefinition h m⟩ io
  refine squeeze_zero_norm' (a := fun n => ∑ _a : Fin T.c, ∑ _b : Fin T.c, δ n) ?_ (by simpa using (e1.const_mul (T.c : ℝ)).const_mul (T.c : ℝ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  split_ifs with d
  · rw [Finset.sum_congr rfl (g := fun z => ‖∑ a : Fin T.c, 1 * io ((cj T (F ^ (a : ℕ))).tr n z)‖ ^ 2) fun z hz => by
      have hz := (mem_rationalPointFinset av hn).1 hz
      rw [I.2 n hn z hz, Finset.sum_range, map_sum]; simp only [Sys.tr, conjugate_eigenvalues_eq h T hF _ hn hz, one_mul], sum_norm_sq_sum_eq_sum_gram,
      show (T.c : ℂ) = ∑ a : Fin T.c, ∑ b : Fin T.c, if a = b then 1 else 0 by simp]
    simp only [Finset.sum_div Finset.univ, ← Finset.sum_sub_distrib, map_one, one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ => e3 n hn i i' d d))
  · rw [Finset.sum_eq_zero fun z hz => by rw [I.2 n hn z ((mem_rationalPointFinset av hn).1 hz)]; simp [Sys.tr, InductionUnramifiedTrace.ev0 h T d]]
    have := e2 n
    simp only [Complex.ofReal_zero, zero_div, sub_zero, norm_zero]; positivity
theorem exists_place_deg_eq_of_large (xm : SimpleSystemTraceIndependence) (hl : l ≠ C.p) : ∃ n₀, ∀ n, n₀ ≤ n → ∃ V : P ka K, V.1 ∉ S ∧ V.deg = n :=
  exists_place_deg_eq_of_le xm h hl av ⟨1, 1, le_rfl, 1, fun _ _ => continuous_const, ⟨⊥, inferInstance, fun _ i j => by rw [Subsingleton.elim i j]; simp⟩, fun _ _ _ _ _ => rfl⟩
    ((simple_iff h _).2 ⟨le_rfl, eq_top_iff.2 fun x _ => by
      have : x = x ⟨0, one_pos⟩ ⟨0, one_pos⟩ • (1 : Matrix (Fin 1) (Fin 1) _) := by ext i j; fin_cases i; fin_cases j; simp
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩) rfl
theorem sat (W : Sys C l S) (c1 : W.c = 1) (V : P ka K) (hV : V.1 ∉ S) : 1 ≤ V.deg ∧ (W.sat ka V).card = W.d ∧ ∃ z ∈ RationalChartPoints C S V.deg, ∀ W : Sys C l S, W.c = 1 → W.sat ka V = W.ev V.deg z := by
  have dg := FunctionFieldLFunctionRoots₂.one_le_place_deg h.2.2.2.1 V
  obtain ⟨z, hz, u, a, b⟩ := av.2.1 V hV
  have : ∀ W : Sys C l S, W.c = 1 → W.sat ka V = W.ev V.deg z := fun W c1 => by simpa [Nat.div_self dg] using (eigenvalues_eq_satake_map_pow localSystem_roots_holds h av W c1 dg hz a V b dvd_rfl).symm
  exact ⟨dg, this W c1 ▸ (((av.2.2.2.2 W).1 _ dg z hz).1 (c1 ▸ one_dvd _ : W.c ∣ _)).1, z, hz, this⟩
end PadicSections.G.FunctionFieldLanglands.CuspidalMatchingPowerSums
