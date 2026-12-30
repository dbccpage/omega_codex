import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.SimpleRoots₂
open Polynomial IntermediateField

theorem root_eq_of_map_eq_of_bezout {R F : Type} [CommRing R] [IsDomain R] [CommRing F] (ev : R →+* F) {h a b : R[X]} {d P Q : R}
    (e : a * h + b * derivative h = C d) (hd : ev d ≠ 0) (hP : h.IsRoot P) (hQ : h.IsRoot Q) (v : ev P = ev Q) : P = Q := by
  by_contra n
  obtain ⟨k, rfl⟩ := dvd_iff_isRoot.2 hP
  have kQ : k.eval Q = 0 := by
    have := hQ.eq_zero
    rw [eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm n))
  have e' : d = b.eval P * k.eval P := by
    have := congrArg (eval P) e
    simp at this
    exact this.symm
  apply hd
  rw [e', map_mul, ← eval₂_at_apply ev P (p := k), v, eval₂_at_apply, kQ, map_zero, mul_zero]

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem natDegree_minpoly_le_finrank_mul (F : Type) [Field F] [Algebra K F] [Algebra F E] [IsScalarTower K F E] [FiniteDimensional K F] {x : E} (i : IsIntegral F x) :
    (minpoly K x).natDegree ≤ Module.finrank K F * (minpoly F x).natDegree := by
  have := adjoin.finiteDimensional i
  have := Module.Finite.trans (R := K) F F⟮x⟯
  have l := minpoly.natDegree_le (A := K) (AdjoinSimple.gen F x)
  rw [← minpoly.algHom_eq (F⟮x⟯.val.restrictScalars K) Subtype.val_injective, ← Module.finrank_mul_finrank K F F⟮x⟯, adjoin.finrank i] at l
  exact l

theorem natDegree_minpoly_le_finrank_mul_of_monic (K' : IntermediateField K E) [FiniteDimensional K K'] {p : E[X]} (m : p.Monic) (c : ∀ i, p.coeff i ∈ K') {x : E}
    (r : p.eval x = 0) : (minpoly K x).natDegree ≤ Module.finrank K K' * p.natDegree := by
  obtain ⟨q, e, dq, mq⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap K' E)
    ((lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, c i⟩, rfl⟩) m
  have z : aeval x q = 0 := by rw [← eval_map_algebraMap, e, r]
  have i : IsIntegral K' x := ⟨q, mq, z⟩
  exact (natDegree_minpoly_le_finrank_mul K' i).trans (Nat.mul_le_mul_left _ (dq ▸ natDegree_le_of_dvd (minpoly.dvd K' x z) mq.ne_zero))

theorem exists_isRoot_of_galois_descent [IsGalois K E] {h a b : K[X][X]} {d : K[X]} (e : a * h + b * derivative h = C d) {t x : K} (hd : d.eval t ≠ 0) {P : E[X]}
    (hP : (h.map (mapRingHom (algebraMap K E))).IsRoot P) (v : algebraMap K E x = P.eval (algebraMap K E t)) : ∃ y, h.IsRoot y := by
  have e' := congrArg (Polynomial.map (mapRingHom (algebraMap K E))) e
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, map_C] at e'
  have f : ∀ σ : Gal(E/K), P.map (σ : E →+* E) = P := fun σ => by
    have s : (σ : E →+* E).comp (algebraMap K E) = algebraMap K E := RingHom.ext σ.commutes
    have r := hP.map (f := mapRingHom (σ : E →+* E))
    rw [Polynomial.map_map, mapRingHom_comp, s] at r
    refine root_eq_of_map_eq_of_bezout (evalRingHom (algebraMap K E t)) e' ?_ r hP ?_
    · rw [coe_evalRingHom, coe_mapRingHom, eval_map_apply]
      exact (_root_.map_ne_zero _).2 hd
    · have := eval_map_apply (p := P) (σ : E →+* E) (algebraMap K E t)
      rw [← v, RingHom.coe_coe, σ.commutes, σ.commutes] at this
      rw [coe_evalRingHom, ← v]
      exact this
  obtain ⟨y, rfl⟩ := (mem_lifts (f := algebraMap K E) P).1 ((lifts_iff_coeff_lifts P).2 fun i =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => by
      have := congrArg (coeff · i) (f σ)
      simpa using this)
  exact ⟨y, IsRoot.of_map (f := mapRingHom (algebraMap K E)) hP (map_injective _ (algebraMap K E).injective)⟩

theorem exists_finiteDimensional_containing_coeffs [Algebra.IsAlgebraic K E] (M : IntermediateField K E) (S : Finset E) (H : Finset M[X][X]) (s : ∀ y ∈ S, y ∈ M) :
    ∃ K' : IntermediateField K E, FiniteDimensional K K' ∧ K' ≤ M ∧ (∀ y ∈ S, y ∈ K') ∧ ∀ h ∈ H, ∀ i j, (((h.coeff i).coeff j : M) : E) ∈ K' := by
  classical
  let T : Finset E := S ∪ (H.biUnion fun h => h.coeffs.biUnion coeffs).image Subtype.val
  refine ⟨adjoin K (T : Set E), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, adjoin_le_iff.2 fun y m => ?_,
    fun y m => subset_adjoin K _ (Finset.mem_union_left _ m), fun h m i j => ?_⟩
  · rcases Finset.mem_union.1 m with m | m
    · exact s y m
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 m
      exact z.2
  by_cases z : (h.coeff i).coeff j = 0
  · rw [z]; exact zero_mem _
  refine subset_adjoin K _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨h, m,
    Finset.mem_biUnion.2 ⟨h.coeff i, coeff_mem_coeffs fun e => z ?_, coeff_mem_coeffs z⟩⟩)))
  rw [e, coeff_zero]

theorem eval_mem_of_coeff_mem (K' : IntermediateField K E) {p : E[X]} (c : ∀ i, p.coeff i ∈ K') {t : E} (m : t ∈ K') : p.eval t ∈ K' := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (c i) (pow_mem m i)
end HilbertianFields.HilbertianProofs.SimpleRoots₂
