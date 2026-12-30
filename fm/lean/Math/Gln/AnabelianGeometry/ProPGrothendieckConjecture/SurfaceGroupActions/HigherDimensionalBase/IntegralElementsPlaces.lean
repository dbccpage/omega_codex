import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Polynomial ProPGrothendieck.SenTheoryCharts
theorem exists_horner_tail_valuation {Ω : Type} [Field Ω] (q : Polynomial Ω) {z : Ω} (z0 : z ≠ 0) (e : q.eval z = 0) (j : ℕ) : ∃ H : Ω, ∀ W : ValuationSubring Ω, (∀ i, q.coeff i ∈ W) →
    H ∈ W ∧ (W.valuation z < 1 → W.valuation (H - q.coeff j) < 1) ∧ (z ∉ W → W.valuation H < 1) := by
  rw [eval_eq_sum_range' (n := j + (q.natDegree + 1)) (by omega), Finset.sum_range_add, Finset.sum_range_succ'] at e
  set T := ∑ i ∈ Finset.range q.natDegree, q.coeff (j + (i + 1)) * z ^ i with hT
  set B := ∑ i ∈ Finset.range j, q.coeff i * z⁻¹ ^ (j - 1 - i) with hB
  have k : q.coeff j + z * T = -(z⁻¹ * B) := by
    apply mul_left_cancel₀ (pow_ne_zero j z0)
    rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm, ← e, mul_add, add_comm (z ^ j * q.coeff j), hT, hB]
    simp only [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i m => ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 m)
      rw [show i + d + 1 - 1 - i = d by omega, inv_pow]; field_simp; ring
    · congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · simp [mul_comm]
  refine ⟨q.coeff j + z * T, fun W c => ?_⟩
  have a : z ∈ W → T ∈ W := fun m => sum_mem fun i _ => mul_mem (c _) (pow_mem m _)
  have b : z ∉ W → W.valuation (q.coeff j + z * T) < 1 := fun n => by
    have m : z⁻¹ ∈ W := (W.mem_or_inv_mem z).resolve_left n
    have s : B ∈ W := sum_mem fun i _ => mul_mem (c _) (pow_mem m _)
    rw [k, Valuation.map_neg, map_mul]
    refine mul_lt_one_of_lt_of_le ?_ ((W.valuation_le_one_iff _).2 s)
    rw [← W.mem_nonunits_iff, W.mem_nonunits_iff_or, inv_inv]; exact .inr n
  refine ⟨?_, fun l => ?_, b⟩
  · by_cases m : z ∈ W
    · exact add_mem (c _) (mul_mem m (a m))
    · exact (W.valuation_le_one_iff _).1 (b m).le
  · rw [add_sub_cancel_left, map_mul]
    exact mul_lt_one_of_lt_of_le l ((W.valuation_le_one_iff _).2 (a ((W.valuation_le_one_iff _).1 l.le)))
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {u : X.Ω}
theorem mem_integral_iff_forall_places (z : X.Ω) : z ∈ CoordinateIntegralClosure (Qb p) ![u] ↔ ∀ V ∈ X.PP u Set.univ, z ∈ V := by
  have e := iInf_valuationSubring_superset (s := ((Algebra.adjoin (Qb p) (Set.range ![u])).toSubring : Set X.Ω))
  rw [Subring.closure_eq] at e
  have k : ∀ V : X.ValuationRings, ((Algebra.adjoin (Qb p) (Set.range ![u])).toSubring : Set X.Ω) ⊆ V.toSubring ↔ (∀ a, X.c a ∈ V) ∧ u ∈ V := fun V => by
    rw [Algebra.adjoin_eq_ring_closure, SetLike.coe_subset_coe, Subring.closure_le]
    simp [Set.range_subset_iff, Set.insert_subset_iff, and_comm, c_eq_algebraMap₂]
  refine Iff.trans (b := z ∈ (integralClosure (Algebra.adjoin (Qb p) (Set.range ![u])).toSubring X.Ω).toSubring) Iff.rfl ?_
  rw [← e, Subring.mem_iInf]
  refine ⟨fun h V m => h ⟨V, (k V).2 ⟨c_mem_valuationSubring m.1, m.2.1⟩⟩, fun h V => ?_⟩
  by_cases t : V.1 = ⊤
  · rw [t]; trivial
  · exact h V.1 ⟨Pl_iff_ne_top_and_c_mem.2 ⟨t, ((k _).1 V.2).1⟩, ((k _).1 V.2).2, trivial⟩
theorem exists_place_of_point (ht : Transcendental (Qb p) u) (x : RationalPoints₂ (Qb p) ![u]) : ∃ V ∈ X.PP u Set.univ, ∀ a, x a = X.ev V a := by
  obtain ⟨V, l, n⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (CoordinateIntegralClosure (Qb p) ![u]).toSubring) (RingHom.ker x) (RingHom.ker_ne_top x)
  have k : ∀ a : CoordinateIntegralClosure (Qb p) ![u], V.valuation (a.1 - X.c (x a)) < 1 := fun a =>
    V.mem_nonunits_iff.1 (n ⟨(a - algebraMap (Qb p) (CoordinateIntegralClosure (Qb p) ![u]) (x a) : CoordinateIntegralClosure (Qb p) ![u]), show x _ = 0 by simp, rfl⟩)
  have v : IsPlaceTrivialOnConstants ℚ_[p] V := Pl_iff_ne_top_and_c_mem.2 ⟨fun t => by
    rcases Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 (k (tA _ _ 0)) with h | h
    · exact ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 h).symm⟩)
    · exact h (t ▸ trivial), fun a => l ((CoordinateIntegralClosure (Qb p) ![u]).algebraMap_mem a)⟩
  exact ⟨V, ⟨v, l (tA _ ![u] 0).2, trivial⟩, fun a => (ev_eq_of_valuation_sub_c_lt_one v (k a)).symm⟩
theorem exists_relation_coeff_eval_ne_zero (ht : Transcendental (Qb p) u) (z : X.Ω) (c : Qb p) : ∃ q : (Qb p)[X][X], (q.map (aeval u).toRingHom).eval z = 0 ∧ ∃ j, (q.coeff j).eval c ≠ 0 := by
  classical
  have i : AlgebraicIndependent (Qb p) ![u] := algebraicIndependent_unique_type_iff.2 ht
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [X.dim])).isAlgebraic
  rw [show Set.range ![u] = {u} by simp, Algebra.adjoin_singleton_eq_range_aeval] at b
  obtain ⟨r, r0, e⟩ := b.isAlgebraic z
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (aeval u : (Qb p)[X] →ₐ[Qb p] X.Ω).rangeRestrict.toRingHom (AlgHom.rangeRestrict_surjective _) r
  have q0 : q ≠ 0 := fun h => r0 (by simp [h])
  rw [aeval_def, eval₂_map] at e
  refine ⟨q.primPart, ?_, ?_⟩
  · rw [eval_map]; exact eval₂_primPart_eq_zero (transcendental_iff_injective.1 ht) q0 e
  · by_contra h
    push Not at h
    exact not_isUnit_X_sub_C c (q.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).2 fun j => dvd_iff_isRoot.2 (h j)))
theorem place_le_of_zeros (ht : Transcendental (Qb p) u) {V V' : X.ValuationRings} (m : V ∈ X.PP u Set.univ) (m' : V' ∈ X.PP u Set.univ)
    (h : ∀ z ∈ CoordinateIntegralClosure (Qb p) ![u], X.ev V' z = 0 → X.ev V z = 0) : V ≤ V' := fun y hy => by
  by_contra n
  have n' : y - X.c (X.ev V y) ∉ V' := fun k => n (by simpa using add_mem k (c_mem_valuationSubring m'.1 (X.ev V y)))
  have l := valuation_sub_placeValue_lt_one m.1 hy
  generalize y - X.c (X.ev V y) = z at n' l
  obtain ⟨q, e, j, c⟩ := exists_relation_coeff_eval_ne_zero ht z (X.ev V u)
  obtain ⟨H, k⟩ := exists_horner_tail_valuation _ (fun h : z = 0 => n' (h ▸ zero_mem _)) e j
  have g : ∀ W ∈ X.PP u Set.univ, ∀ i, (q.map (aeval u).toRingHom).coeff i ∈ W := fun W w i => by
    rw [coeff_map]; exact (aeval_mem_and_ev_aeval w.1 w.2.1 _).1
  have a := h H ((mem_integral_iff_forall_places H).2 fun W w => (k W (g W w)).1) ((ev_eq_zero_iff_valuation_lt_one m'.1 (k _ (g _ m')).1).2 ((k _ (g _ m')).2.2 n'))
  have b := (ev_eq_zero_iff_valuation_lt_one m.1 (sub_mem (k _ (g _ m)).1 (g _ m j))).2 ((k _ (g _ m)).2.1 l)
  rw [place_ev_sub m.1 (k _ (g _ m)).1 (g _ m j), a, zero_sub, neg_eq_zero, coeff_map] at b
  exact c ((aeval_mem_and_ev_aeval m.1 m.2.1 _).2.symm.trans b)
theorem m_cl : CurveIntegralElementsPointsPlaces := fun _ _ _ _ _ ht => ⟨mem_integral_iff_forall_places, exists_place_of_point ht, fun _ m _ m' h =>
  le_antisymm (place_le_of_zeros ht m m' fun z a => (h z a).2) (place_le_of_zeros ht m' m fun z a => (h z a).1)⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
