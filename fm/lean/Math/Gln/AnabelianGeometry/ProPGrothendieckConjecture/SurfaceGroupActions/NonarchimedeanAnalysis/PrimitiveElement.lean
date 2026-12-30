import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ValuesAtPlace

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
section
variable {k Ω C : Type} [Field k] [Field Ω] [Algebra k Ω] [NormedField C] {ι : k →+* C} {t : Ω}
theorem norm_eval_le_sum_coeff_mul_pow₂ (q : C[X]) {M : ℕ} (h : q.natDegree ≤ M) (τ : C) : ‖q.eval τ‖ ≤ (∑ i ∈ Finset.range (M + 1), ‖q.coeff i‖) * max 1 ‖τ‖ ^ M := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i m => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)))) (norm_nonneg _)
theorem norm_root_le_sum_coeff_add_one {q : C[X]} (m : q.Monic) {x : C} (r : q.IsRoot x) : ‖x‖ ≤ ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ + 1 := by
  have := (r.norm_lt_cauchyBound m.ne_zero).le
  rw [cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  have s : (Finset.range q.natDegree).sup (‖q.coeff ·‖₊) ≤ ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖₊ :=
    Finset.sup_le fun i m => Finset.single_le_sum (f := fun i => ‖q.coeff i‖₊) (fun _ _ => by positivity) m
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left s 1))
theorem exists_aeval_eq_of_mem_adjoin (a : Algebra.adjoin k {t}) : ∃ p : k[X], aeval t p = a.1 :=
  (Algebra.adjoin_singleton_eq_range_aeval k t).le a.2
theorem exists_placeValue_polynomial_bound {x : Ω} (i : IsIntegral (Algebra.adjoin k {t}) x) : ∃ (K : ℝ) (M : ℕ), ∀ (V : ValuationSubring Ω) (φ : V →+* k), ReadsValuesAtPlace ι V φ → t ∈ V →
    x ∈ V ∧ ‖vl ι x V‖ ≤ K * max 1 ‖vl ι t V‖ ^ M := by
  obtain ⟨P, m, e⟩ := i
  choose r hr using exists_aeval_eq_of_mem_adjoin (k := k) (t := t)
  let M := (Finset.range P.natDegree).sup fun i => ((r (P.coeff i)).map ι).natDegree
  refine ⟨∑ i ∈ Finset.range P.natDegree, ∑ j ∈ Finset.range (M + 1), ‖((r (P.coeff i)).map ι).coeff j‖ + 1, M, fun V φ h tV => ?_⟩
  let j : Algebra.adjoin k {t} →+* V := (algebraMap (Algebra.adjoin k {t}) Ω).codRestrict V fun a => by
    change a.1 ∈ V
    rw [← hr]; exact (readsValuesAtPlace_aeval h tV _).1
  have c : (algebraMap V Ω).comp j = algebraMap (Algebra.adjoin k {t}) Ω := rfl
  have xV : x ∈ V := by
    obtain ⟨y, o⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := Ω)).1 ⟨P.map j, m.map j, by rw [eval₂_map, c, e]⟩
    exact o ▸ y.2
  refine ⟨xV, ?_⟩
  have z : P.eval₂ j ⟨x, xV⟩ = 0 := Subtype.ext (by
    change algebraMap V Ω _ = 0
    rw [hom_eval₂, c]; exact e)
  have R : (P.map ((ι.comp φ).comp j)).IsRoot (vl ι x V) := by
    rw [IsRoot, eval_map, h.1 ⟨x, xV⟩]
    exact (hom_eval₂ P j (ι.comp φ) ⟨x, xV⟩).symm.trans (by rw [z, map_zero])
  refine (norm_root_le_sum_coeff_add_one (m.map _) R).trans ?_
  rw [m.natDegree_map, add_mul, Finset.sum_mul, one_mul]
  refine add_le_add (Finset.sum_le_sum fun i o => ?_) (one_le_pow₀ (le_max_left _ _))
  refine le_of_eq_of_le ?_ (norm_eval_le_sum_coeff_mul_pow₂ _ (Finset.le_sup (f := fun i => ((r (P.coeff i)).map ι).natDegree) o) _)
  rw [coeff_map, ← (readsValuesAtPlace_aeval h tV _).2, hr]
  exact congrArg _ (h.1 (j (P.coeff i))).symm
theorem exists_aeval_mul_isIntegral [Algebra.IsAlgebraic k⟮t⟯ Ω] (x : Ω) : ∃ p : k[X], aeval t p ≠ 0 ∧ IsIntegral (Algebra.adjoin k {t}) (aeval t p * x) := by
  obtain ⟨a, n, i⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := k⟮t⟯) x)).exists_integral_multiple
  obtain ⟨p, e⟩ := exists_aeval_eq_of_mem_adjoin a
  exact ⟨p, by rw [e]; exact fun o => n (Subtype.ext o), by rw [e]; exact i⟩
theorem exists_finset_eq_zero_of_placeValue_eq_zero [Algebra.IsAlgebraic k⟮t⟯ Ω] (x : Ω) : ∃ Z : Finset C, ∀ (V : ValuationSubring Ω) (φ : V →+* k), ReadsValuesAtPlace ι V φ → t ∈ V → x ∈ V →
    vl ι t V ∉ Z → vl ι x V = 0 → x = 0 := by
  obtain ⟨p, n, i⟩ := exists_aeval_mul_isIntegral (k := k) (t := t) x⁻¹
  obtain ⟨_, _, i⟩ := exists_placeValue_polynomial_bound (ι := ι) i
  refine ⟨(p.map ι).roots.toFinset, fun V φ h tV xV z o => by_contra fun x0 => z ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (by rintro rfl; simp at n)), IsRoot, ← (readsValuesAtPlace_aeval h tV p).2,
    ← inv_mul_cancel_right₀ x0 (aeval t p), placeValue_mul_of_readsValuesAtPlace h (i V φ h tV).1 xV, o, mul_zero]
end
theorem exists_primitive_element_openSubgroup {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] (H : OpenSubgroup (Ω ≃ₐ[K] Ω)) :
    H.toSubgroup.FiniteIndex ∧ ∃ β : Ω, ∀ s : Ω ≃ₐ[K] Ω, s β = β ↔ s ∈ H := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois K Ω := inferInstance
  have := Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  have e : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = H.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  have : FiniteDimensional K (IntermediateField.fixedField H.toSubgroup) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact H.isOpen)
  obtain ⟨β, h⟩ := Field.exists_primitive_element K (IntermediateField.fixedField H.toSubgroup)
  have h' : K⟮β.1⟯ = IntermediateField.fixedField H.toSubgroup := by
    rw [← IntermediateField.lift_adjoin_simple, h, IntermediateField.lift_top]
  refine ⟨β, fun s => ⟨fun o => ?_, fun o => β.2 ⟨s, o⟩⟩⟩
  change s ∈ H.toSubgroup
  rw [← e, ← h', ← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
  exact fun f m => (Subgroup.zpowers_le (H := MulAction.stabilizer _ β.1)).2 o m
theorem prm_of_plc : ValuesAtPlaces → FibreSeparatingPrimitiveElement := by
  intro P p _ C _ _ _ _ _ hp k Ω _ _ _ _ ι t _ _ B D tr H
  obtain ⟨a, b, -, c, -⟩ := P p C hp k Ω ι t B D tr
  have : CharZero k := ι.charZero
  obtain ⟨f, α, h⟩ := exists_primitive_element_openSubgroup H
  obtain ⟨q, n, i⟩ := exists_aeval_mul_isIntegral (k := k) (t := t) α
  have qK : aeval t q ∈ k⟮t⟯ := IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
  have h' : ∀ s : Ω ≃ₐ[k⟮t⟯] Ω, s (aeval t q * α) = aeval t q * α ↔ s ∈ H := fun s => by
    rw [map_mul, show s (aeval t q) = aeval t q from s.commutes ⟨_, qK⟩, mul_right_inj' n, h]
  generalize aeval t q * α = β at i h'
  obtain ⟨K, M, i⟩ := exists_placeValue_polynomial_bound (ι := ι) i
  choose Z hZ using exists_finset_eq_zero_of_placeValue_eq_zero (ι := ι) (t := t)
  refine ⟨f, β, ((minpoly k⟮t⟯ β).aroots Ω).toFinset.biUnion fun x => Z (x - β), K, M, fun V m => ?_⟩
  obtain ⟨φ, g⟩ := exists_readsValuesAtPlace (a V m.1) (b V m.1)
  have βV := (i V φ g m.2.1).1
  refine ⟨βV, (i V φ g m.2.1).2, fun s => ?_⟩
  rw [((c s V).2.2.2 β).2, ← inv_mem_iff, ← h']
  refine ⟨fun o => ?_, fun o => by rw [o]⟩
  have m' := (c s V).2.1 ⟨m.1, m.2.1, fun o => m.2.2 (Finset.mem_union_left _ o)⟩
  obtain ⟨φ', g'⟩ := exists_readsValuesAtPlace (a _ m'.1) (b _ m'.1)
  have sV := ((c s V).2.2.2 β).1.1 (i _ φ' g' m'.2.1).1
  refine sub_eq_zero.1 (hZ _ V φ g m.2.1 (sub_mem sV βV) (fun z => m.2.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, ?_, z⟩))) (by rw [readsValuesAtPlace_sub g sV βV, o, sub_self]))
  rw [Multiset.mem_toFinset, mem_aroots]
  exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral β), by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
end ProPGrothendieck.SurfaceActionLimitTower.A
