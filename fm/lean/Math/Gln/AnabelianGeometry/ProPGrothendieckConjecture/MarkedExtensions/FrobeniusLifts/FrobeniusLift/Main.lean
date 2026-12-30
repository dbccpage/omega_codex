import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.PowerMap

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Polynomial IntermediateField
theorem kf_alg {k Ω : Type} [Field k] [Finite k] [Field Ω] [Algebra k Ω] {y : Ω} : y ∈ algebraicClosure k Ω ↔ y = 0 ∨ IsOfFinOrder y := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun n => ?_, ?_⟩
  · have := adjoin.finiteDimensional (mem_algebraicClosure_iff'.1 h)
    have : Finite k⟮y⟯ := Module.finite_of_finite k
    have := Fintype.ofFinite k⟮y⟯
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.sub_pos_of_lt Fintype.one_lt_card, congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one (AdjoinSimple.gen k y) fun e => n (congrArg Subtype.val e))⟩
  · rintro (rfl | h)
    · exact zero_mem _
    obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact mem_algebraicClosure_iff'.2 (IsIntegral.of_pow n0 (e ▸ isIntegral_one))
theorem kf_one {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {y : Ω} (h : IsOfFinOrder y) : A.valuation y = 1 := by
  obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact (pow_eq_one_iff_left n0.ne').1 (by rw [← map_pow, e, map_one])
theorem kf_add {C : Type} [Field C] [Infinite C] (p : ℕ) [Fact p.Prime] [CharP C p] {q : ℕ} (q0 : q ≠ 0) (h : ∀ y : C, (y + 1) ^ q = y ^ q + 1) : ∃ n, q = p ^ n := by
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd q0 p (Fact.out : p.Prime).ne_one
  have : ((X + 1) ^ m : C[X]) = X ^ m + 1 := Polynomial.funext fun y => (iterateFrobenius C p n).injective (by
    simp only [eval_pow, eval_add, eval_X, eval_one, iterateFrobenius_def]
    rw [add_pow_char_pow, ← pow_mul', ← pow_mul', h, one_pow])
  have := congrArg (fun f => (derivative f).eval 0) this
  have m0 : (m : C) ≠ 0 := fun e => hm ((CharP.cast_eq_zero_iff C p m).1 e)
  obtain _ | _ | m := m
  · simp at hm
  · exact ⟨n, by simp⟩
  · simp only [derivative_pow, derivative_add, derivative_X, derivative_one] at this
    exact absurd (by simpa using this) m0
theorem kf_ex {k K Ω : Type} [Field k] [Finite k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {S : Set (ValuationSubring K)} (fg : (⊤ : IntermediateField k K).FG)
    (tr : Algebra.trdeg k K = 1) (hS : S.Finite) : ∃ (s : Ω ≃ₐ[K] Ω) (q : ℕ), 1 < q ∧ IsFrobeniusOffSet S s q := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (tr.trans_ne one_ne_zero)).1
  have : ∀ V : ValuationSubring K, ∃ g : k[X], g ≠ 0 ∧ ∀ f : k[X], f ≠ 0 → V.valuation (aeval x f) < 1 → V.valuation (aeval x g) < 1 := fun V => by
    by_cases h : ∃ f : k[X], f ≠ 0 ∧ V.valuation (aeval x f) < 1
    · exact h.imp fun f a => ⟨a.1, fun _ _ _ => a.2⟩
    · exact ⟨1, one_ne_zero, fun f a b => absurd ⟨f, a, b⟩ h⟩
  choose g g0 hg using this
  obtain ⟨P, P0, hP⟩ : ∃ P : k[X], P ≠ 0 ∧ ∀ V ∈ S, g V ∣ P := ⟨∏ V ∈ hS.toFinset, g V, Finset.prod_ne_zero_iff.2 fun V _ => g0 V, fun V m => Finset.dvd_prod_of_mem _ (hS.mem_toFinset.2 m)⟩
  have dg : (1 + X * P).natDegree ≠ 0 := by rw [← C_1, natDegree_C_add, natDegree_X_mul P0]; omega
  have u0 : 1 + X * P ≠ 0 := fun e => dg (by rw [e, natDegree_zero])
  let j : k[X] →+* Ω := (algebraMap K Ω).comp (aeval x).toRingHom
  have ij : Function.Injective j := (algebraMap K Ω).injective.comp (transcendental_iff_injective.1 hx)
  obtain ⟨A, a1, a2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := j.range) (Ideal.span {j.rangeRestrict (1 + X * P)}) fun e => by
    obtain ⟨⟨_, f, rfl⟩, h⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    exact dg (natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one f (ij (by rw [map_mul, map_one]; exact congrArg Subtype.val h))))
  replace a2 : A.valuation (j (1 + X * P)) < 1 := a2 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have ht := hx.aeval _ dg (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 u0))
  have := ((algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ => aeval x (1 + X * P))).2 ht).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [tr]) |>.isAlgebraic_field
  rw [Set.range_const] at this
  have := fg_top_iff.1 fg
  have : Algebra.EssFiniteType k⟮aeval x (1 + X * P)⟯ K := .of_comp k _ _
  have : FiniteDimensional k⟮aeval x (1 + X * P)⟯ K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨n, n0, hn⟩ := kf_res (k := k) (A.comap (algebraMap K Ω)) (fun c => a1 ⟨C c, by simp [j]⟩) (t := aeval x (1 + X * P)) (fun e => ht (e ▸ isAlgebraic_zero)) ((kf_cm _ _ _).2 a2)
  obtain ⟨s, hs⟩ := kf_frob (K := K) (ringChar k) n A fun c m => by simpa using (kf_cm _ _ _).1 (hn c m)
  refine ⟨s, _, Nat.one_lt_pow n0.ne' (Fact.out : (ringChar k).Prime).one_lt, A, ?_, fun m => ?_, hs⟩
  · rintro rfl
    exact (ValuationSubring.mem_nonunits_iff_or _).1 a2 |>.elim ((map_ne_zero_iff _ ij).2 u0) fun h => h trivial
  · obtain ⟨f, e⟩ := hP _ m
    refine a2.ne ?_
    rw [map_add, map_one, e, mul_left_comm, map_mul]
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((A.valuation_le_one_iff _).2 (a1 ⟨_, rfl⟩))).trans_lt ((kf_cm _ _ _).1 (hg _ _ u0 ((kf_cm _ _ _).2 a2)))
theorem kf_holds : FrobeniusElementsStatement := by
  rintro k K Ω _ _ _ _ _ _ _ S _ fg tr hS rfl
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  have := (kf_gal (K := K) (Ω := Ω) (ringChar k)).1
  refine ⟨this, kf_ex fg tr hS, fun s q q1 ⟨A, a1, a2, a3⟩ => ?_⟩
  let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let L := algebraicClosure k Ω
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  have : IsGalois k L := ⟨⟩
  have := charP_of_injective_algebraMap (algebraMap k L).injective (ringChar k)
  obtain ⟨r, hr⟩ : ∃ r : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[k] L), ∀ g y, (r g y : Ω) = g y :=
    ⟨(AlgEquiv.restrictNormalHom L).comp (.mk' (fun g => g.restrictScalars k) fun _ _ => rfl), fun g y => AlgEquiv.restrictNormal_commutes (g.restrictScalars k) L y⟩
  have f1 : ∀ y : Ω, IsOfFinOrder y → s y = y ^ q := fun y h => by
    have m : y ∈ L := kf_alg.2 (.inr h)
    refine sub_eq_zero.1 ((kf_alg.1 (sub_mem (hr s ⟨y, m⟩ ▸ (r s ⟨y, m⟩).2) (pow_mem m q))).resolve_right fun o => ?_)
    exact (a3 y ((A.valuation_le_one_iff _).1 (kf_one A h).le)).ne (kf_one A o)
  have f2 : ∀ y : L, r s y = y ^ q := fun y => Subtype.ext ((hr s y).trans ((kf_alg.1 y.2).elim (fun e => show s y = y.1 ^ q by rw [e, map_zero, zero_pow (by omega)]) (f1 _)))
  refine ⟨kf_add (C := L) _ (by omega) fun y => by rw [← f2, ← f2, map_add, map_one], f1, fun t => ⟨A.comap (t.symm : Ω →+* Ω), fun e => a1 (top_le_iff.1 fun y _ => ?_), ?_, fun y m => (kf_cm _ _ _).2 ?_⟩,
    fun n => ⟨A, a1, a2, ?_⟩, ?_⟩
  · simpa using (e.ge trivial : t y ∈ A.comap (t.symm : Ω →+* Ω))
  · convert a2 using 2
    ext; simp
  · simpa using a3 _ m
  · induction n with
    | zero => simp
    | succ n ih =>
      intro y m
      have o : s y ∈ A := by simpa using add_mem ((A.valuation_le_one_iff _).1 (a3 y m).le) (pow_mem m q)
      have := Valuation.map_add_lt _ (ih _ o) (kf_pow o (pow_mem m q) (a3 y m) (q ^ n))
      rwa [sub_add_sub_cancel, ← pow_mul, ← pow_succ', ← AlgEquiv.mul_apply, ← pow_succ] at this
  set H := (fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} ⊔ Subgroup.zpowers s).topologicalClosure
  have cr : Continuous r := kf_cont r fun z => by
    convert stabilizer_isOpen_of_isIntegral (K := K) (z : Ω) using 1
    exact Set.ext fun g => Subtype.ext_iff.trans (by rw [hr]; rfl)
  have : T2Space (L ≃ₐ[k] L) := krullTopology_t2
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨H.map r, ((Subgroup.isClosed_topologicalClosure _).isCompact.image cr).isClosed⟩
  have fin : {y : L | (X ^ q - X : L[X]).IsRoot y}.Finite := finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero _ q1)
  refine H.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((fin.isOpen_biInter fun y _ => stabilizer_isOpen_of_isIntegral (K := K) (y : Ω)).mem_nhds (by simp)) fun t ht => ?_)
  obtain ⟨h, m, o⟩ : r t ∈ H.map r := e.le ((mem_fixingSubgroup_iff _ _).2 fun y hy => Subtype.ext ((hr t y).trans (Set.mem_iInter₂.1 ht y (by
    have : r s y = y := hy ⟨_, s, Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers s)), rfl⟩
    simp [← f2, this]))))
  refine (H.mul_mem_cancel_left (H.inv_mem m)).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left fun y => ?_))
  refine (hr _ ⟨y, kf_alg.2 (.inr y.2)⟩).symm.trans ?_
  rw [map_mul, map_inv, o, inv_mul_cancel]; rfl
end ProPGrothendieck.MarkedExtensions₂.B
