import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t f : X.Ω}
theorem aeval_ne_zero_of_transcendental (ht : Transcendental (Qb p) t) {Q : (Qb p)[X]} (h : Q ≠ 0) : aeval t Q ≠ 0 := fun e => ht ⟨Q, h, e⟩
theorem exists_monic_coprime_aeval_div (ht : Transcendental (Qb p) t) (h : f ∈ (Qb p)⟮t⟯) : ∃ P Q : (Qb p)[X], Q.Monic ∧ IsCoprime P Q ∧ f = aeval t P / aeval t Q := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 h
  by_cases s0 : s = 0
  · exact ⟨0, 1, monic_one, isCoprime_one_right, by simp [s0]⟩
  let u : RatFunc (Qb p) := algebraMap _ _ r / algebraMap _ _ s
  refine ⟨u.num, u.denom, u.monic_denom, u.isCoprime_num_denom, ?_⟩
  rw [div_eq_div_iff (aeval_ne_zero_of_transcendental ht s0) (aeval_ne_zero_of_transcendental ht u.denom_ne_zero), ← map_mul, ← map_mul, (RatFunc.num_mul_eq_mul_denom_iff s0).2 rfl]
theorem value_aeval_div {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) (P : (Qb p)[X]) {Q : (Qb p)[X]} (h : Q.eval (X.ev V t) ≠ 0) :
    aeval t P / aeval t Q ∈ V ∧ X.ev V (aeval t P / aeval t Q) = P.eval (X.ev V t) / Q.eval (X.ev V t) := by
  rw [← (aeval_mem_and_ev_aeval v m Q).2] at h ⊢
  rw [← (aeval_mem_and_ev_aeval v m P).2]
  exact div_mem_and_ev_div v (aeval_mem_and_ev_aeval v m P).1 (aeval_mem_and_ev_aeval v m Q).1 h
theorem denom_eval_ne_zero_of_mem_place (ht : Transcendental (Qb p) t) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) {P Q : (Qb p)[X]} (q : Q ≠ 0) (c : IsCoprime P Q) (h : aeval t P / aeval t Q ∈ V) :
    Q.eval (X.ev V t) ≠ 0 := fun e => by
  have := place_ev_mul v h (aeval_mem_and_ev_aeval v m Q).1
  rw [div_mul_cancel₀ _ (aeval_ne_zero_of_transcendental ht q), (aeval_mem_and_ev_aeval v m Q).2, (aeval_mem_and_ev_aeval v m P).2, e, mul_zero] at this
  obtain ⟨a, b, k⟩ := c
  simpa [e, this] using congrArg (eval (X.ev V t)) k
theorem exists_ratFunc_value_eq (ht : Transcendental (Qb p) t) (h : f ∈ (Qb p)⟮t⟯) : ∃ r : RatFunc (Qb p), f = aeval t r.num / aeval t r.denom ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V →
    (f ∈ V ↔ r.denom.eval (X.ev V t) ≠ 0) ∧ (f ∈ V → X.ev V f = r.eval (RingHom.id _) (X.ev V t)) := by
  obtain ⟨P, Q, q, -, rfl⟩ := exists_monic_coprime_aeval_div ht h
  let u : RatFunc (Qb p) := algebraMap _ _ P / algebraMap _ _ Q
  have e : aeval t P / aeval t Q = aeval t u.num / aeval t u.denom := by
    rw [div_eq_div_iff (aeval_ne_zero_of_transcendental ht q.ne_zero) (aeval_ne_zero_of_transcendental ht u.denom_ne_zero), ← map_mul, ← map_mul, (RatFunc.num_mul_eq_mul_denom_iff q.ne_zero).2 rfl]
  refine ⟨u, e, fun V v m => ?_⟩
  rw [e]
  have k := denom_eval_ne_zero_of_mem_place ht v m u.denom_ne_zero u.isCoprime_num_denom
  exact ⟨⟨k, fun h => (value_aeval_div v m _ h).1⟩, fun h => (value_aeval_div v m _ (k h)).2⟩
theorem value_eq_of_mem_placesOver (ht : Transcendental (Qb p) t) (h : f ∈ (Qb p)⟮t⟯) {z : Qb p} {V W : X.ValuationRings} (a : V ∈ X.PP t {z}) (b : W ∈ X.PP t {z}) (m : f ∈ V) : f ∈ W ∧ X.ev W f = X.ev V f := by
  obtain ⟨r, -, k⟩ := exists_ratFunc_value_eq ht h
  have e : X.ev W t = X.ev V t := b.2.2.trans a.2.2.symm
  have n := (k W b.1 b.2.1).1.2 (e ▸ (k V a.1 a.2.1).1.1 m)
  exact ⟨n, by rw [(k W b.1 b.2.1).2 n, (k V a.1 a.2.1).2 m, e]⟩
theorem isAlgebraic_adjoin_transcendental (ht : Transcendental (Qb p) t) : Algebra.IsAlgebraic (Qb p)⟮t⟯ X.Ω := by
  have i : AlgebraicIndependent (Qb p) ![t] := algebraicIndependent_unique_type_iff.2 ht
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [X.dim])).isAlgebraic_field
  rwa [show Set.range ![t] = {t} by simp] at b
theorem isGalois_adjoin_transcendental (ht : Transcendental (Qb p) t) : IsGalois (Qb p)⟮t⟯ X.Ω :=
  have := isAlgebraic_adjoin_transcendental ht
  have : IsAlgClosure (Qb p)⟮t⟯ X.Ω := ⟨inferInstance, this⟩
  {}
theorem apply_eq_self_of_mem_adjoin {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (h : f ∈ (Qb p)⟮t⟯) : s f = f := by
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs
  induction h using adjoin_induction with
  | mem x h => exact h ▸ a
  | algebraMap x => exact b x
  | add x y _ _ h k => rw [map_add, h, k]
  | inv x _ h => rw [map_inv₀, h]
  | mul x y _ _ h k => rw [map_mul, h, k]
theorem mem_pointwiseFixer_iff_exists_algEquiv {s : X.Au} : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ↔ ∃ g : X.Ω ≃ₐ[(Qb p)⟮t⟯] X.Ω, ∀ x, g x = s x :=
  ⟨fun h => ⟨{ s.toRingEquiv with commutes' := fun x => apply_eq_self_of_mem_adjoin h x.2 }, fun _ => rfl⟩, fun ⟨g, h⟩ => mem_Fx_insert_Cs_iff.2
    ⟨h t ▸ g.commutes ⟨t, mem_adjoin_simple_self _ t⟩, fun a => h _ ▸ g.commutes (algebraMap (Qb p) _ a)⟩⟩
theorem exists_mem_pointwiseFixer_eq_algEquiv (g : X.Ω ≃ₐ[(Qb p)⟮t⟯] X.Ω) : ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∀ x, s x = g x :=
  ⟨(g.restrictScalars (Qb p)).restrictScalars ℚ_[p], mem_pointwiseFixer_iff_exists_algEquiv.2 ⟨g, fun _ => rfl⟩, fun _ => rfl⟩
theorem mem_adjoin_iff_fixed (ht : Transcendental (Qb p) t) : f ∈ (Qb p)⟮t⟯ ↔ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s f = f := by
  refine ⟨fun h s hs => apply_eq_self_of_mem_adjoin hs h, fun h => ?_⟩
  have := isGalois_adjoin_transcendental ht
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (Qb p)⟮t⟯) f).2 fun g => by
    obtain ⟨s, m, e⟩ := exists_mem_pointwiseFixer_eq_algEquiv g; rw [← e, h s m]
  exact y.2
theorem prod_conjugates_eq_map_minpoly (ht : Transcendental (Qb p) t) (f : X.Ω) : ∃ C : Finset X.Ω, (∀ y, y ∈ C ↔ ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s f = y) ∧
    ∏ y ∈ C, (Polynomial.X - Polynomial.C y) = (minpoly (Qb p)⟮t⟯ f).map (algebraMap _ X.Ω) := by
  classical
  have := isGalois_adjoin_transcendental ht
  have i : IsIntegral (Qb p)⟮t⟯ f := Algebra.IsIntegral.isIntegral f
  have m := (minpoly.monic i).map (algebraMap _ X.Ω)
  refine ⟨((minpoly (Qb p)⟮t⟯ f).map (algebraMap _ X.Ω)).roots.toFinset, fun y => ?_, ?_⟩
  · rw [Multiset.mem_toFinset, ← aroots, ← isConjRoot_iff_mem_minpoly_aroots i, IsConjRoot.comm, isConjRoot_iff_exists_algEquiv]
    exact ⟨fun ⟨g, e⟩ => by obtain ⟨s, m, k⟩ := exists_mem_pointwiseFixer_eq_algEquiv g; exact ⟨s, m, (k f).trans e⟩, fun ⟨s, m, e⟩ => by obtain ⟨g, k⟩ := mem_pointwiseFixer_iff_exists_algEquiv.1 m; exact ⟨g, (k f).trans e⟩⟩
  · rw [Finset.prod, Multiset.toFinset_val, (nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable (Qb p)⟮t⟯ f))).dedup]
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic m).symm
theorem value_coeff_prod_X_sub_C {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {ι : Type*} (C : Finset ι) (y : ι → X.Ω) (h : ∀ i ∈ C, y i ∈ V) (n : ℕ) : (∏ i ∈ C, (Polynomial.X - Polynomial.C (y i))).coeff n ∈ V ∧
    X.ev V ((∏ i ∈ C, (Polynomial.X - Polynomial.C (y i))).coeff n) = (∏ i ∈ C, (Polynomial.X - Polynomial.C (X.ev V (y i)))).coeff n := by
  let q : V[X] := ∏ i ∈ C.attach, (Polynomial.X - Polynomial.C ⟨y i, h i i.2⟩)
  have a : ∏ i ∈ C, (Polynomial.X - Polynomial.C (y i)) = q.map V.subtype := by
    rw [← Finset.prod_attach]; simp [q, Polynomial.map_prod]
  have b : ∏ i ∈ C, (Polynomial.X - Polynomial.C (X.ev V (y i))) = q.map (placeValueRingHom v) := by
    rw [← Finset.prod_attach]; simp [q, Polynomial.map_prod, placeValueRingHom_apply]
  rw [a, b, coeff_map, coeff_map]
  exact ⟨(q.coeff n).2, rfl⟩
end ProPGrothendieck.SenTheoryCharts
