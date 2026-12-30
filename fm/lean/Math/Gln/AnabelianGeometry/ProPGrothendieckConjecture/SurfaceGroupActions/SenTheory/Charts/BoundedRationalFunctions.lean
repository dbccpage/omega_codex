import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GenericPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology NNReal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t f : X.Ω}
theorem sz_at {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : IsSizePredicate fun f M => f ∈ V ∧ ‖X.ev V f‖₊ ≤ M :=
  ⟨fun M => ⟨zero_mem _, by simp [place_ev_zero v]⟩, ⟨one_mem _, by simp [placeValue_one v]⟩, ⟨neg_mem (one_mem _), by simp [place_ev_neg v (one_mem _), placeValue_one v]⟩,
    fun h k => ⟨add_mem h.1 k.1, by rw [place_ev_add v h.1 k.1]; exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le h.2 k.2)⟩,
    fun h k => ⟨mul_mem h.1 k.1, by rw [place_ev_mul v h.1 k.1, nnnorm_mul]; exact mul_le_mul' h.2 k.2⟩⟩
theorem isSizePredicate_mem_place (V : X.ValuationRings) : IsSizePredicate fun f _ => f ∈ V := ⟨fun _ => zero_mem _, one_mem _, neg_mem (one_mem _), add_mem, mul_mem⟩
theorem root_mem_place_and_value_le {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {n : ℕ} {a : ℕ → X.Ω} {M : ℝ≥0} (e : f ^ n + ∑ i ∈ Finset.range n, a i * f ^ i = 0)
    (h : ∀ i < n, a i ∈ V ∧ ‖X.ev V (a i)‖₊ ≤ M ^ (n - i)) : f ∈ V ∧ ‖X.ev V f‖₊ ≤ M := by
  have m : f ∈ V := (V.valuation_le_one_iff _).1 (valuation_root_le_of_coeff_le _ e fun i l => by rw [one_pow]; exact (V.valuation_le_one_iff _).2 (h i l).1)
  have k : ∀ i ∈ Finset.range n, a i * f ^ i ∈ V := fun i l => mul_mem (h i (Finset.mem_range.1 l)).1 (pow_mem m i)
  refine ⟨m, valuation_root_le_of_coeff_le (NormedField.valuation (K := Qb p)) (a := fun i => X.ev V (a i)) ?_ fun i l => (h i l).2⟩
  rw [← place_ev_zero v, ← e, place_ev_add v (pow_mem m n) (sum_mem k), place_ev_pow v m, place_ev_sum v _ _ k]
  exact congrArg _ (Finset.sum_congr rfl fun i l => by rw [place_ev_mul v (h i (Finset.mem_range.1 l)).1 (pow_mem m i), place_ev_pow v m])
theorem exists_equation_isSizePredicate_coeff (ht : Transcendental (Qb p) t) (f : X.Ω) : ∃ (C : Finset X.Ω) (n : ℕ) (a : ℕ → X.Ω), (∀ y, y ∈ C ↔ ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s f = y) ∧ (∀ i, a i ∈ (Qb p)⟮t⟯) ∧
    f ^ n + ∑ i ∈ Finset.range n, a i * f ^ i = 0 ∧ ∀ B M, IsSizePredicate B → (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), B (s f) M) → ∀ i < n, B (a i) (M ^ (n - i)) := by
  obtain ⟨C, h, e⟩ := prod_conjugates_eq_map_minpoly ht f
  have m : (∏ y ∈ C, (Polynomial.X - Polynomial.C y)).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have d : (∏ y ∈ C, (Polynomial.X - Polynomial.C y)).natDegree = C.card := natDegree_finsetProd_X_sub_C_eq_card C id
  refine ⟨C, C.card, (∏ y ∈ C, (Polynomial.X - Polynomial.C y)).coeff, h, fun i => by rw [e, coeff_map]; exact Subtype.prop _, ?_, fun B M b k i l =>
    b.coeff C.val (fun r u => by obtain ⟨s, u, rfl⟩ := (h r).1 u; exact k s ‹_›) l.le⟩
  have z : (∏ y ∈ C, (Polynomial.X - Polynomial.C y)).eval f = 0 := by rw [e, eval_map_algebraMap, minpoly.aeval]
  rw [eval_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, one_mul, d, add_comm] at z
  exact z
variable (t) in
def circleGenericPlacesFilter (ρ : ℝ≥0) : Filter X.ValuationRings := ⨅ A : Finset (Qb p), 𝓟 {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ t ∈ V ∧ ∀ a ∈ A, ‖X.ev V t - a‖₊ = max ρ ‖a‖₊}
theorem circleGenericPlacesFilter_ev (ρ : ℝ≥0) (A : Multiset (Qb p)) : ∀ᶠ V in circleGenericPlacesFilter t ρ, IsPlaceTrivialOnConstants ℚ_[p] V ∧ t ∈ V ∧ ‖X.ev V t‖₊ = ρ ∧ ∀ a ∈ A, ‖X.ev V t - a‖₊ = max ρ ‖a‖₊ := by
  classical
  exact mem_iInf_of_mem (insert 0 A.toFinset) (mem_principal.2 fun V h => ⟨h.1, h.2.1, by simpa using h.2.2 0 (by simp), fun a m => h.2.2 a (by simp [m])⟩)
theorem circleGenericPlacesFilter_ne (ne : ∀ z, (X.PP t {z}).Nonempty) {b : Qb p} (hb : b ≠ 0) : (circleGenericPlacesFilter t ‖b‖₊).NeBot := by
  classical
  refine iInf_neBot_of_directed (directed_of_isDirected_le fun A B h => principal_mono.2 fun V k => ⟨k.1, k.2.1, fun a m => k.2.2 a (Finset.mem_of_subset h m)⟩) fun A => principal_neBot_iff.2 ?_
  obtain ⟨z, -, k⟩ := exists_generic_point_on_circle A.finite_toSet 0 hb
  obtain ⟨V, h⟩ := ne z
  exact ⟨V, h.1, h.2.1, fun a m => by rw [h.2.2]; ext; simpa using k a m⟩
theorem exists_generic_value_eq_gauss_valuation (ht : Transcendental (Qb p) t) (h : f ∈ (Qb p)⟮t⟯) {ρ : ℝ≥0} (r : ρ ≠ 0) : ∃ G : ℝ≥0, (∀ᶠ V in circleGenericPlacesFilter t ρ, f ∈ V ∧ ‖X.ev V f‖₊ = G) ∧
    ∀ w : Valuation X.Ω ℝ≥0, (∀ a, w (X.c a) = ‖a‖₊) → (∀ a, w (t - X.c a) = max ρ ‖a‖₊) → w f = G := by
  obtain ⟨P, Q, q, -, rfl⟩ := exists_monic_coprime_aeval_div ht h
  refine ⟨circleGaussNorm ρ P / circleGaussNorm ρ Q, (circleGenericPlacesFilter_ev ρ (P.roots + Q.roots)).mono fun V ⟨v, m, _, k⟩ => ?_, fun w a b => ?_⟩
  · have a := circleGaussNorm_eval _ ρ P fun a u => k a (Multiset.mem_add.2 (.inl u))
    have b := circleGaussNorm_eval _ ρ Q fun a u => k a (Multiset.mem_add.2 (.inr u))
    have := value_aeval_div v m P (Q := Q) (nnnorm_ne_zero_iff.1 (b ▸ circleGaussNorm_ne r q.ne_zero))
    exact ⟨this.1, by rw [this.2, nnnorm_div, a, b]⟩
  · rw [map_div₀, ← circleGaussNorm_eq (w : X.Ω →* ℝ≥0) a t ρ P fun x _ => b x, ← circleGaussNorm_eq (w : X.Ω →* ℝ≥0) a t ρ Q fun x _ => b x]; rfl
theorem exists_valuation_over_circle (ht : Transcendental (Qb p) t) {ρ : ℝ≥0} (r : ρ ≠ 0) [(circleGenericPlacesFilter t ρ).NeBot] :
    ∃ w : Valuation X.Ω ℝ≥0, (∀ a, w (X.c a) = ‖a‖₊) ∧ ∀ a, w (t - X.c a) = max ρ ‖a‖₊ := by
  let U := Ultrafilter.of (circleGenericPlacesFilter t ρ)
  have le : (U : Filter X.ValuationRings) ≤ circleGenericPlacesFilter t ρ := Ultrafilter.of_le _
  have pl : ∀ᶠ V in (U : Filter X.ValuationRings), IsPlaceTrivialOnConstants ℚ_[p] V := ((circleGenericPlacesFilter_ev ρ 0).mono fun _ h => h.1).filter_mono le
  have bd : ∀ f, ∃ M, ∀ᶠ V in (U : Filter X.ValuationRings), f ∈ V ∧ ‖X.ev V f‖₊ ≤ M := fun f => by
    obtain ⟨C, n, a, -, k, e, -⟩ := exists_equation_isSizePredicate_coeff ht f
    choose G hG _ using fun i => exists_generic_value_eq_gauss_valuation ht (k i) r
    refine ⟨max 1 ((Finset.range n).sup G), (pl.and ((((Finset.range n).eventually_all).2 fun i _ => hG i).filter_mono le)).mono fun V ⟨v, h⟩ => root_mem_place_and_value_le v e fun i l => ?_⟩
    have m := Finset.mem_range.2 l
    exact ⟨(h i m).1, (h i m).2.trans_le (((Finset.le_sup m).trans (le_max_right _ _)).trans (le_self_pow₀ (le_max_left _ _) (by omega)))⟩
  have mem : ∀ f, ∀ᶠ V in (U : Filter X.ValuationRings), f ∈ V := fun f => (bd f).elim fun _ h => h.mono fun _ k => k.1
  have lm : ∀ f, ∃ x, Tendsto (fun V => ‖X.ev V f‖₊) U (𝓝 x) := fun f => by
    obtain ⟨M, h⟩ := bd f
    obtain ⟨x, -, k⟩ := (isCompact_Icc (a := 0) (b := M)).ultrafilter_le_nhds (U.map fun V => ‖X.ev V f‖₊) (le_principal_iff.2 (h.mono fun V k => ⟨zero_le, k.2⟩))
    exact ⟨x, k⟩
  choose w hw using lm
  have cs : ∀ f x, (∀ᶠ V in (U : Filter X.ValuationRings), x = ‖X.ev V f‖₊) → w f = x := fun f x h => tendsto_nhds_unique (hw f) (tendsto_const_nhds.congr' h)
  refine ⟨⟨⟨⟨w, cs _ _ (pl.mono fun V v => by simp [place_ev_zero v])⟩, cs _ _ (pl.mono fun V v => by simp [placeValue_one v]), fun f g => ?_⟩, fun f g => ?_⟩,
    fun a => cs _ _ (pl.mono fun V v => by rw [placeValue_const v]), fun a => cs _ _ (((circleGenericPlacesFilter_ev ρ {a}).filter_mono le).mono fun V h => ?_)⟩
  · exact tendsto_nhds_unique (hw _) (((hw f).mul (hw g)).congr' ((pl.and ((mem f).and (mem g))).mono fun V h => by simp only [place_ev_mul h.1 h.2.1 h.2.2, nnnorm_mul]))
  · exact le_of_tendsto_of_tendsto (hw _) ((hw f).max (hw g)) ((pl.and ((mem f).and (mem g))).mono fun V h => by
      simpa only [place_ev_add h.1 h.2.1 h.2.2] using IsUltrametricDist.nnnorm_add_le_max _ _)
  · rw [place_ev_sub h.1 h.2.1 (c_mem_valuationSubring h.1 a), placeValue_const h.1, h.2.2.2 a (by simp)]
variable (c : AnnulusChart X)
theorem circleGenericPlacesFilter_y {b : Qb p} (m : b ∈ c.chartEndRadii) (A : Multiset (Qb p)) : ∀ᶠ V in circleGenericPlacesFilter (c.τ 0) ‖b‖₊, V ∈ c.Y0 ∧ ‖X.ev V (c.τ 0)‖ = ‖b‖ ∧ ∀ a ∈ A, ‖X.ev V (c.τ 0)‖ ≤ ‖X.ev V (c.τ 0) - a‖ := by
  refine (circleGenericPlacesFilter_ev _ (A + (c.g.map (algebraMap ℤ (Qb p))).roots)).mono fun V ⟨v, u, r, k⟩ => ?_
  have k' := fun a h => NNReal.coe_le_coe.2 ((r.trans_le (le_max_left _ _)).trans (k a h).ge)
  have r' : ‖X.ev V (c.τ 0)‖ = ‖b‖ := congrArg NNReal.toReal r
  exact ⟨⟨v, u, generic_end_point_mem_chart c m r' fun a h => k' a (Multiset.mem_add.2 (.inr h)), fun e => m.1 (by rw [e] at r'; simpa using r'.symm)⟩, r', fun a h => k' a (Multiset.mem_add.2 (.inl h))⟩
theorem chart_maximumPrinciple_rationalFunction (ne : ∀ z, (X.PP (c.τ 0) {z}).Nonempty) (h : f ∈ (Qb p)⟮c.τ 0⟯) (y : ∀ V ∈ c.Y, f ∈ V) {M : ℝ≥0}
    (k : ∀ b ∈ c.chartEndRadii, ∀ᶠ V in circleGenericPlacesFilter (c.τ 0) ‖b‖₊, ‖X.ev V f‖₊ ≤ M) : c.Bd f M := by
  obtain ⟨P, Q, q, co, rfl⟩ := exists_monic_coprime_aeval_div c.tr h
  have n : ∀ z ∈ c.Z, Q.eval z ≠ 0 := fun z u => by
    obtain ⟨V, v, m, rfl⟩ := ne z
    exact denom_eval_ne_zero_of_mem_place c.tr v m q.ne_zero co (y V ⟨v, m, u⟩)
  refine fun V v => ⟨y V v, (value_aeval_div v.1 v.2.1 P (n _ v.2.2)).2 ▸ chart_maximumPrinciple_polynomial_div c P Q q.ne_zero n (fun b m => ?_) _ v.2.2⟩
  have := circleGenericPlacesFilter_ne ne m.1
  obtain ⟨W, ⟨u, r, g⟩, l⟩ := ((circleGenericPlacesFilter_y c m P.roots).and (k b m)).exists
  exact ⟨_, u.2.2.1, r, g, (value_aeval_div u.1 u.2.1 P (n _ u.2.2.1)).2 ▸ l⟩
theorem Bd_of_rational_of_eventually_bounded (ne : ∀ z, (X.PP (c.τ 0) {z}).Nonempty) (h : f ∈ (Qb p)⟮c.τ 0⟯) {M : ℝ≥0}
    (k : ∀ᶠ z in cofinite, z ∈ c.Z → ∀ V ∈ X.PP (c.τ 0) {z}, f ∈ V ∧ ‖X.ev V f‖₊ ≤ M) : c.Bd f M := by
  obtain ⟨P, Q, q, co, rfl⟩ := exists_monic_coprime_aeval_div c.tr h
  intro V v
  have l : ‖P.eval (X.ev V (c.τ 0))‖ ≤ M * ‖Q.eval (X.ev V (c.τ 0))‖ := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[≠] (X.ev V (c.τ 0))) ((P.continuous.norm.tendsto _).mono_left nhdsWithin_le_nhds)
      (((continuous_const.mul Q.continuous.norm).tendsto _).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [k.filter_mono (nhdsNE_le_cofinite _), mem_nhdsWithin_of_mem_nhds ((chart_isOpen c).mem_nhds v.2.2)] with z a b
    obtain ⟨W, u⟩ := ne z
    have n := denom_eval_ne_zero_of_mem_place c.tr u.1 u.2.1 q.ne_zero co (a b W u).1
    have e : ‖_‖ ≤ (M : ℝ) := (a b W u).2
    rw [(value_aeval_div u.1 u.2.1 P n).2, norm_div, div_le_iff₀ (norm_pos_iff.2 n), u.2.2] at e
    exact e
  have n : Q.eval (X.ev V (c.τ 0)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero, norm_le_zero_iff] at l
    obtain ⟨a, b, k⟩ := co
    simpa [e, l] using congrArg (eval (X.ev V (c.τ 0))) k
  exact ⟨(value_aeval_div v.1 v.2.1 P n).1, by rwa [(value_aeval_div v.1 v.2.1 P n).2, norm_div, div_le_iff₀ (norm_pos_iff.2 n)]⟩
end ProPGrothendieck.SenTheoryCharts
