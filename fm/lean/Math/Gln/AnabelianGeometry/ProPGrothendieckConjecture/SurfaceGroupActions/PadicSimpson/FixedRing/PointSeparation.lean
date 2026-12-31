import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.MultiplicationBoundedBelow
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.RestrictionMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.CompletedRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.ChartRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.SeparatingElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c) (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2)
theorem ge_act {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (W : c.Y) (a : M.A) : M.e ⟨s.1 • W.1, smul_mem_Y_of_mem_G s.2 W.2⟩ (s • a) = M.e W a := by
  rw [M.eq s W _ a rfl, res_eq_one_iff_fixes_Cs.2 hs]; exact one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _
theorem ge_k {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (z : ℂ_[p]) : s • M.k z = M.k z := by
  rw [M.k_act (fun _ hs _ m => smul_mem_Y_of_mem_G hs m), res_eq_one_iff_fixes_Cs.2 hs]
  exact congrArg M.k (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _)
theorem ge_z (hg : c.g = Polynomial.X) {z : Qb p} : z ∈ c.Z ↔ ‖z‖ = 1 := by
  simp only [AnnulusChart.Z, hg, aeval_X, Set.mem_setOf_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨h ▸ bas_norm_ϖ c, h.le, h⟩⟩
theorem ge_y0 (hg : c.g = Polynomial.X) {V : X.ValuationRings} (h : V ∈ c.Y) : V ∈ c.Y0 := ⟨h.1, h.2.1, h.2.2, fun e => by
  have := (ge_z hg).1 h.2.2
  rw [show X.ev V (c.τ 0) = 0 from e, norm_zero] at this
  exact zero_ne_one this⟩
include ev hp
theorem chartRing_map_const (a : Qb p) : M.j (X.c a) = M.k a := M.inj fun V => by rw [M.ej _ (const_mem_boundedUnramified ev hp a), M.ek, placeValue_const V.2.1]
theorem ge_unit {a : M.A} (h : ∀ W, 1 ≤ ‖M.e W a‖) : IsUnit a := by
  obtain ⟨_, ⟨f, hf, rfl⟩, d⟩ := M.de.exists_dist_lt a one_pos
  rw [dist_comm, dist_eq_norm] at d
  have l : ∀ W : c.Y, 1 ≤ ‖X.ev W f‖ := fun W => by
    by_contra n
    refine (h W).not_gt ?_
    rw [show a = M.j f + -(M.j f - a) by ring, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((re_e_le M _ _).trans_lt (by rwa [norm_neg])))
    rw [model_eval_map_eq_algebraMap_eval M hf, norm_algebraMap_padicComplex]; exact not_le.1 n
  have n : ∀ W : c.Y, X.ev W f ≠ 0 := fun W e => by have := l W; rw [e, norm_zero] at this; linarith
  have b : c.Bd f⁻¹ 1 := fun V m => ⟨(inv_mem_and_ev_inv m.1 (mem_valuationSubring_of_mem_chart_ring hf m) (n ⟨V, m⟩)).1, by
    rw [(inv_mem_and_ev_inv m.1 (mem_valuationSubring_of_mem_chart_ring hf m) (n ⟨V, m⟩)).2, norm_inv]; exact inv_le_one_of_one_le₀ (l ⟨V, m⟩)⟩
  have r : f⁻¹ ∈ c.Rb := ⟨(unramifiedSubfield c).inv_mem hf.1, _, b⟩
  have o : M.j f * M.j f⁻¹ = 1 := M.inj fun V => by
    rw [map_mul, model_eval_map_eq_algebraMap_eval M hf, model_eval_map_eq_algebraMap_eval M r, (inv_mem_and_ev_inv V.2.1 (mem_valuationSubring_of_mem_chart_ring hf V.2) (n V)).2, ← map_mul, mul_inv_cancel₀ (n V), map_one, map_one]
  have : IsUnit (1 - (M.j f - a) * M.j f⁻¹) := isUnit_one_sub_of_norm_lt_one ((norm_mul_le _ _).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) ((norm_model_map_le_iff M r).2 b)).trans_lt d))
  rw [sub_mul, o, sub_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left this
theorem ge_T (W : c.Y) : M.e W (M.j (c.τ 0)) = X.ev W (c.τ 0) := M.ej _ (tau_mem_boundedUnramified ev hp 0) W
theorem chartRing_map_parameter_sub_const (z : Qb p) : M.j (c.τ 0 - X.c z) = M.j (c.τ 0) - M.k z := by rw [model_map_sub ev hp M (tau_mem_boundedUnramified ev hp 0) (const_mem_boundedUnramified ev hp z), chartRing_map_const M ev hp]
theorem ge_nz (gm : MaximumPrinciple₂) (z : ℂ_[p]) (a : M.A) (h : (M.j (c.τ 0) - M.k z) * a = 0) : a = 0 := by
  by_cases e : ∃ y : Qb p, (y : ℂ_[p]) = z
  · obtain ⟨y, rfl⟩ := e
    obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_model_mul ev gm hp M ((boundedUnramifiedSubring₂ c ev hp).sub_mem (tau_mem_boundedUnramified ev hp 0) (const_mem_boundedUnramified ev hp y))
      (fun e => c.tr (isAlgebraic_Qb_iff_mem_Cs.2 ⟨y, (sub_eq_zero.1 e).symm⟩))
    have := hC a
    rwa [chartRing_map_parameter_sub_const M ev hp, h, norm_zero, mul_zero, norm_le_zero_iff] at this
  · refine M.inj fun W => ?_
    have := congrArg (M.e W) h
    rw [map_mul, map_sub, M.ek, ge_T M ev hp, map_zero, mul_eq_zero, sub_eq_zero] at this
    rw [map_zero]; exact this.resolve_left fun k => e ⟨_, k⟩
theorem smul_parameter_sub_const_eq_self {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (z : ℂ_[p]) : s • (M.j (c.τ 0) - M.k z) = M.j (c.τ 0) - M.k z := by
  rw [smul_sub, ge_k M hs, M.j_act ev hp s (tau_mem_boundedUnramified ev hp 0), mem_chartGroup_iff_fixes_coord.1 s.2]
theorem ge_pol (P : (Qb p)[X]) : aeval (c.τ 0) P ∈ c.Rb := by
  rw [aeval_eq_sum_range]
  exact (boundedUnramifiedSubring₂ c ev hp).sum_mem fun i _ => by
    rw [Algebra.smul_def]; exact (boundedUnramifiedSubring₂ c ev hp).mul_mem (const_mem_boundedUnramified ev hp _) ((boundedUnramifiedSubring₂ c ev hp).pow_mem (tau_mem_boundedUnramified ev hp 0) _)
theorem ge_root (hg : c.g = Polynomial.X) (m : Ideal M.A) [hm : m.IsPrime] {P : (Qb p)[X]} (h0 : P ≠ 0) (h : M.j (aeval (c.τ 0) P) ∈ m) :
    ∃ z : Qb p, ‖z‖ = 1 ∧ P.eval z = 0 ∧ M.j (c.τ 0) - M.k z ∈ m := by
  have e : M.j (aeval (c.τ 0) P) = M.k P.leadingCoeff * (P.roots.map fun z : Qb p => M.j (c.τ 0) - M.k z).prod := M.inj fun V => by
    rw [model_eval_map_eq_algebraMap_eval M (ge_pol ev hp P), (aeval_mem_and_ev_aeval V.2.1 V.2.2.1 P).2, (IsAlgClosed.splits P).eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod,
      Multiset.map_map, Multiset.map_map, M.ek]
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, map_sub, M.ek, ge_T M ev hp]; rfl
  rw [e, m.unit_mul_mem_iff_mem (IsUnit.map M.k (show IsUnit (P.leadingCoeff : ℂ_[p]) from IsUnit.map (algebraMap (Qb p) ℂ_[p]) (leadingCoeff_ne_zero.2 h0).isUnit)), hm.multiset_prod_mem_iff_exists_mem] at h
  obtain ⟨_, a, b⟩ := h
  obtain ⟨z, a', rfl⟩ := Multiset.mem_map.1 a
  refine ⟨z, by_contra fun n => hm.ne_top (m.eq_top_of_isUnit_mem b (ge_unit M ev hp fun W => ?_)), isRoot_of_mem_roots a', b⟩
  have := (ge_z hg).1 W.2.2.2
  rw [← chartRing_map_parameter_sub_const M ev hp, model_eval_map_eq_algebraMap_eval M ((boundedUnramifiedSubring₂ c ev hp).sub_mem (tau_mem_boundedUnramified ev hp 0) (const_mem_boundedUnramified ev hp z)), norm_algebraMap_padicComplex, place_ev_sub W.2.1 W.2.2.1 (c_mem_valuationSubring W.2.1 z), placeValue_const W.2.1,
    norm_sub_eq_max_of_norm_ne_norm (this ▸ Ne.symm n), this]
  exact le_max_left _ _
theorem ge_zero (hg : c.g = Polynomial.X) (m : Ideal M.A) [hm : m.IsPrime] {x : X.Ω} (hx : x ∈ c.Rb) (h0 : x ≠ 0) (h : M.j x ∈ m) :
    ∃ z : Qb p, ‖z‖ = 1 ∧ M.j (c.τ 0) - M.k z ∈ m ∧ ∀ V ∈ X.PP (c.τ 0) {z}, ∃ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), X.ev V (s x) = 0 := by
  classical
  obtain ⟨C, hC, e⟩ := prod_conjugates_eq_map_minpoly c.tr x
  have r : ∀ y ∈ C, y ∈ boundedUnramifiedSubring₂ c ev hp := fun y hy => by
    obtain ⟨s, hs, rfl⟩ := (hC y).1 hy
    exact map_mem_boundedUnramified ev hp (mem_chartGroup_iff_fixes_coord.2 (mem_Fx_insert_Cs_iff.1 hs).1) hx
  have f : ∏ y ∈ C, (-y) ∈ (Qb p)⟮c.τ 0⟯ := by
    have := congrArg (eval 0) e
    simp only [eval_prod, eval_sub, eval_X, eval_C, zero_sub, eval_zero_map] at this
    rw [this]; exact Subtype.prop _
  have rb : ∀ D ⊆ C, ∏ y ∈ D, (-y) ∈ c.Rb := fun D d => (boundedUnramifiedSubring₂ c ev hp).prod_mem fun y hy => neg_mem (r y (d hy))
  obtain ⟨P, Q, q, cp, e⟩ := exists_monic_coprime_aeval_div c.tr f
  rw [eq_div_iff (aeval_ne_zero_of_transcendental c.tr q.ne_zero)] at e
  have xC : x ∈ C := (hC x).2 ⟨1, one_mem _, rfl⟩
  obtain ⟨z, a, b, d⟩ := ge_root M ev hp hg m (P := P) (by
    rintro rfl
    rw [map_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at e
    rcases e with ⟨y, hy, e⟩ | e
    · obtain ⟨s, -, rfl⟩ := (hC y).1 hy
      exact h0 (by simpa using e)
    · exact aeval_ne_zero_of_transcendental c.tr q.ne_zero e) (by
    rw [← e, model_map_mul ev hp M (rb C le_rfl) (ge_pol ev hp Q), ← Finset.mul_prod_erase _ _ xC, neg_mul_comm,
      model_map_mul ev hp M hx ((boundedUnramifiedSubring₂ c ev hp).neg_mem (rb _ (Finset.erase_subset _ _)))]
    exact m.mul_mem_right _ (m.mul_mem_right _ h))
  refine ⟨z, a, d, fun V v => ?_⟩
  have vz : X.ev V (c.τ 0) = z := v.2.2
  have y : V ∈ c.Y := ⟨v.1, v.2.1, (ge_z hg).2 (vz ▸ a)⟩
  have := congrArg (X.ev V) e
  rw [place_ev_mul v.1 (mem_valuationSubring_of_mem_chart_ring (rb C le_rfl) y) (aeval_mem_and_ev_aeval v.1 v.2.1 Q).1, (aeval_mem_and_ev_aeval v.1 v.2.1 Q).2, (aeval_mem_and_ev_aeval v.1 v.2.1 P).2, vz, b, mul_eq_zero,
    place_ev_prod v.1 _ _ fun i hi => neg_mem (mem_valuationSubring_of_mem_chart_ring (r i hi) y), Finset.prod_eq_zero_iff] at this
  rcases this with ⟨i, hi, e⟩ | e
  · rw [place_ev_neg v.1 (mem_valuationSubring_of_mem_chart_ring (r i hi) y), neg_eq_zero] at e
    obtain ⟨s, hs, rfl⟩ := (hC i).1 hi
    exact ⟨s, hs, e⟩
  · obtain ⟨u, w, k⟩ := cp
    simpa [b, e] using congrArg (eval z) k
theorem ge_sep (gm : MaximumPrinciple₂) {S : Set X.Ω} (o : S ⊆ c.UnramifiedElements) {V : X.ValuationRings} (hV : V ∈ c.Y0) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃)) (n : s ∉ X.PointwiseFixingSubgroup S) :
    ∃ b ∈ c.Rb, (∀ g ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃ ∪ S), g b = b) ∧ X.ev V (s b) ≠ X.ev V b := by
  have i : ∀ V ∈ c.Y0, ∀ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃ ∪ S) := fun V v s a b =>
    Fx_union_eq_inf _ S ▸ ⟨a, mem_Fx_iff_forall_apply_eq.2 fun x hx => o hx V v s a b⟩
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_separating_element ev hp c.tr hV.1 (i V hV) hs fun k => n (Fx_le_Fx_of_subset Set.subset_union_right k)
  obtain ⟨C, hC, e⟩ := prod_conjugates_eq_map_minpoly c.tr b
  set q := ∏ y ∈ C, (Polynomial.X - Polynomial.C y) with hq
  have mo : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have : ∀ k, ∃ P Q : (Qb p)[X], Q.eval (X.ev V (c.τ 0)) ≠ 0 ∧ q.coeff k * aeval (c.τ 0) Q = aeval (c.τ 0) P := fun k => by
    obtain ⟨P, Q, a, cp, d⟩ := exists_monic_coprime_aeval_div (f := q.coeff k) c.tr (by rw [e, coeff_map]; exact Subtype.prop _)
    refine ⟨P, Q, denom_eval_ne_zero_of_mem_place c.tr hV.1 hV.2.1 a.ne_zero cp (d ▸ (value_coeff_prod_X_sub_C hV.1 C id (fun y hy => ?_) k).1), (eq_div_iff (aeval_ne_zero_of_transcendental c.tr a.ne_zero)).1 d⟩
    obtain ⟨g, a, rfl⟩ := (hC y).1 hy
    exact b2 g a
  choose P Q q0 pq using this
  set D := ∏ k ∈ Finset.range q.natDegree, Q k with hD
  have fx : ∀ g ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), g (aeval (c.τ 0) D) = aeval (c.τ 0) D := fun g a =>
    apply_eq_self_of_mem_adjoin a (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _))
  have fx' : ∀ g ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃ ∪ S), g (aeval (c.τ 0) D * b) = aeval (c.τ 0) D * b := fun g a => by
    rw [map_mul, b1 g a, fx g (Fx_le_Fx_of_subset Set.subset_union_left a)]
  have m : ∀ W ∈ c.Y, aeval (c.τ 0) D * b ∈ W := fun W w => by
    refine rr0_val W.toSubring W le_rfl (rr0_int W.toSubring ((monic_scaleRoots_iff (aeval (c.τ 0) D)).2 mo) (fun k => ?_) ?_)
    · rw [coeff_scaleRoots]
      rcases lt_trichotomy k q.natDegree with l | rfl | l
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt l).ne'
        obtain ⟨E, hE⟩ : Q k ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.2 l)
        rw [hj, pow_succ', ← mul_assoc]
        refine mul_mem ?_ (pow_mem (aeval_mem_and_ev_aeval w.1 w.2.1 _).1 _)
        rw [hE, map_mul, ← mul_assoc, pq]
        exact mul_mem (aeval_mem_and_ev_aeval w.1 w.2.1 _).1 (aeval_mem_and_ev_aeval w.1 w.2.1 _).1
      · rw [mo.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]; exact one_mem _
      · rw [coeff_eq_zero_of_natDegree_lt l, zero_mul]; exact zero_mem _
    · rw [scaleRoots_eval_mul, hq, eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero ((hC b).2 ⟨1, one_mem _, rfl⟩) (by simp))
  obtain ⟨K, hK⟩ := (finite_end_sizes (c := c) ev gm hp (aeval (c.τ 0) D * b)).bddAbove
  refine ⟨_, ⟨fun W w g a k => fx' g (i W w g a k), K, ((gm p X hp c).1 _ K).1.2 ⟨m, fun w a => hK ⟨w, a, rfl⟩⟩⟩, fx', ?_⟩
  have d := aeval_mem_and_ev_aeval hV.1 hV.2.1 D
  rw [map_mul, fx s hs, place_ev_mul hV.1 d.1 (b2 s hs), place_ev_mul hV.1 d.1 (show b ∈ V from b2 1 (one_mem _)), b4, b3, d.2, mul_zero, mul_one, hD, eval_prod]
  exact (Finset.prod_ne_zero_iff.2 fun k _ => q0 k).symm
end
end ProPGrothendieck.PadicSimpsonCocycles
