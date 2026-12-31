import Gln.AnabelianGeometry.CoveringTowers.Example.LineSteps

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Function Polynomial AnabelianReciprocity.Forms.HyperbolicCurveLGroup AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings AnabelianReciprocityLaw.Layers.Places

open scoped Pointwise

def HilbertIrreducibility : Prop :=
  ∀ G : Finset (AlgebraicClosure ℚ)[X][X], (∀ g ∈ G, g.Monic ∧ Irreducible g ∧ 2 ≤ g.natDegree) →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K],
      ∃ s : ℤ, ∀ a ∈ K, ∀ g ∈ G, g.evalEval (s : AlgebraicClosure ℚ) a ≠ 0

namespace Hilbert

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k[X] Ω] {V : ValuationSubring Ω}

theorem exists_no_root [NumberField K] [IsAlgClosure K k] [CharZero k] (h : HilbertIrreducibility)
    (G : Finset k[X][X]) (hG : ∀ g ∈ G, g.Monic ∧ Irreducible g ∧ 2 ≤ g.natDegree) :
    ∃ a : K, ∀ b : K, ∀ g ∈ G, g.evalEval (algebraMap K k a) (algebraMap K k b) ≠ 0 := by
  classical
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  obtain ⟨ι⟩ : Nonempty (k ≃+* AlgebraicClosure ℚ) := ⟨(IsAlgClosure.equivOfAlgebraic ℚ K k _).toRingEquiv⟩
  let j := ((ι : k →+* AlgebraicClosure ℚ).comp (algebraMap K k)).toRatAlgHom
  have finite := j.toLinearMap.finiteDimensional_range
  obtain ⟨s, hs⟩ := @h (G.image (mapEquiv (mapEquiv ι))) (Finset.forall_mem_image.2 fun g hg =>
    ⟨(hG g hg).1.map _, (hG g hg).2.1.map _, (hG g hg).2.2.trans ((hG g hg).1.natDegree_map _).ge⟩)
    j.fieldRange finite
  refine ⟨s, fun b g hg root => hs _ ⟨b, rfl⟩ _ (Finset.mem_image_of_mem _ hg) ?_⟩
  have := map_mapRingHom_evalEval (ι : k →+* AlgebraicClosure ℚ) g (algebraMap K k s) (algebraMap K k b)
  rwa [root, map_zero, map_intCast, map_intCast] at this

theorem irreducible_parabola (z : k) : Irreducible (X ^ 2 - C (X - C z) : k[X][X]) := by
  have monic := monic_X_pow_sub_C (X - C z : k[X]) two_ne_zero
  refine (monic.irreducible_iff_roots_eq_zero_of_degree_le_three natDegree_X_pow_sub_C.ge
    (natDegree_X_pow_sub_C.trans_le (by norm_num))).2 (Multiset.eq_zero_of_forall_notMem fun r hr => ?_)
  have : r ^ 2 = X - C z := by simpa [sub_eq_zero] using isRoot_of_mem_roots hr
  simpa using congrArg natDegree this

variable (K) in
theorem infinite_no_root [NumberField K] [IsAlgClosure K k] [CharZero k] (h : HilbertIrreducibility)
    (G : Finset k[X][X]) (hG : ∀ g ∈ G, g.Monic ∧ Irreducible g ∧ 2 ≤ g.natDegree) :
    {a : K | ∀ b : K, ∀ g ∈ G, g.evalEval (algebraMap K k a) (algebraMap K k b) ≠ 0}.Infinite := fun finite => by
  classical
  obtain ⟨a, ha⟩ := exists_no_root (K := K) h
    (G ∪ finite.toFinset.image fun a => X ^ 2 - C (X - C (algebraMap K k a)))
    (Finset.forall_mem_union.2 ⟨hG, Finset.forall_mem_image.2 fun a _ =>
      ⟨monic_X_pow_sub_C _ two_ne_zero, irreducible_parabola _, natDegree_X_pow_sub_C.ge⟩⟩)
  have mem : a ∈ finite.toFinset := finite.mem_toFinset.2 fun b g hg => ha b g (Finset.mem_union_left _ hg)
  exact ha 0 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)) (by simp [evalEval])

variable (K k Ω) in
def ofPolynomial : K[X] →+* Ω := (algebraMap k[X] Ω).comp (mapRingHom (algebraMap K k))

structure IsDecomposition (V : ValuationSubring Ω) (σ : k ≃ₐ[K] k) (e : Ω ≃+* Ω) : Prop where
  semilinear : Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω)
  mem_iff : ∀ x, e x ∈ V ↔ x ∈ V

namespace IsDecomposition

variable {σ σ' : k ≃ₐ[K] k} {e e' : Ω ≃+* Ω}

theorem one : IsDecomposition V (1 : k ≃ₐ[K] k) 1 :=
  ⟨fun _ => congrArg (algebraMap k[X] Ω) map_id.symm, fun _ => .rfl⟩

theorem mul (h : IsDecomposition V σ e) (h' : IsDecomposition V σ' e') : IsDecomposition V (σ * σ') (e * e') :=
  ⟨fun p => (congrArg e (h'.semilinear p)).trans <|
    (h.semilinear _).trans (congrArg (algebraMap k[X] Ω) (Polynomial.map_map ..)),
    fun x => (h.mem_iff _).trans (h'.mem_iff x)⟩

theorem comp_ofPolynomial (h : IsDecomposition V σ e) :
    (e : Ω →+* Ω).comp (ofPolynomial K k Ω) = ofPolynomial K k Ω :=
  RingHom.ext fun p => (h.semilinear _).trans (congrArg (algebraMap k[X] Ω) (by ext; simp))

end IsDecomposition

theorem exists_residue [IsAlgClosed k] {z : k} (hV : LiesOver V (some z)) {f : k[X][X]} (hf : f.Monic) {x : Ω}
    (hx : aeval x f = 0) : ∃ c : k, f.evalEval z c = 0 ∧ V.valuation (x - algebraMap k[X] Ω (C c)) < 1 := by
  lift x to V using hV.mem_of_isIntegral ⟨f, hf, hx⟩
  let i : k[X] →+* V := (algebraMap k[X] Ω).codRestrict V hV.mem
  let r := IsLocalRing.residue V
  have congruent (y z : V) : r y = r z ↔ V.valuation (y - z) < 1 := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
  let j := (r.comp i).comp C
  have hj : j.comp (evalRingHom z) = r.comp i :=
    RingHom.ext fun p => ((congruent _ _).2 (by simpa [i] using hV.valuation_sub_eval p)).symm
  have root : ((f.map (evalRingHom z)).map j).IsRoot (r x) := by
    have : f.eval₂ i x = 0 := Subtype.ext ((hom_eval₂ f _ V.subtype x).trans hx)
    rw [Polynomial.map_map, hj, IsRoot, eval_map, ← hom_eval₂, this, map_zero]
  obtain ⟨c, hc⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot (hf.map _).ne_zero root
  rw [← hc] at root
  exact ⟨c, (map_evalRingHom_eval ..).symm.trans (root.of_map j.injective), (congruent _ _).1 hc.symm⟩

theorem mapsTo_iff_coeffs (e : Ω →+* Ω) (I : Finset Ω) :
    (∀ y ∈ I, e y ∈ I) ↔ ∀ c ∈ (∏ y ∈ I, (X - C y)).coeffs, e c = c := by
  classical
  have image : (∏ y ∈ I, (X - C y)).map e = ∏ y ∈ I.image e, (X - C y) := by
    simp [Polynomial.map_prod, Finset.prod_image e.injective.injOn]
  refine ⟨fun h c hc => ?_, fun h => Finset.image_subset_iff.1 (Finset.val_injective ?_).subset⟩
  · obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [← coeff_map, image, Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 h)
      (Finset.card_image_of_injective _ e.injective).ge]
  · rw [← roots_prod_X_sub_C, ← roots_prod_X_sub_C, ← image]
    refine congrArg roots (Polynomial.ext fun n => ?_)
    by_cases hn : (∏ y ∈ I, (X - C y)).coeff n = 0
    · rw [coeff_map, hn, map_zero]
    · rw [coeff_map, h _ (coeff_mem_coeffs hn)]

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]

variable (K k) in
theorem exists_primitive [CharZero K] [Algebra.IsAlgebraic K k] (s : Finset Ω) :
    ∃ (θ : Ω) (f : K[X][X]), f.Monic ∧ f.eval₂ (ofPolynomial K k Ω) θ = 0 ∧
      ∀ e e' : Ω →+* Ω, e.comp (ofPolynomial K k Ω) = e'.comp (ofPolynomial K k Ω) → e θ = e' θ →
        ∀ x ∈ s, e x = e' x := by
  let _ := Polynomial.algebra K k
  let _ := (ofPolynomial K k Ω).toAlgebra
  have : IsScalarTower K[X] k[X] Ω := .of_algebraMap_eq' rfl
  have : FaithfulSMul K[X] Ω := (faithfulSMul_iff_algebraMap_injective ..).2
    fun _ _ h => map_injective _ (algebraMap K k).injective (Markings.algebraMap_injective (k := k) (Ω := Ω) h)
  have : Algebra.IsAlgebraic k[X] Ω := (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).2 inferInstance
  have : Algebra.IsAlgebraic K[X] Ω := .trans _ k[X] _
  let _ := RatFunc.liftAlgebra K Ω
  have := RatFunc.isScalarTower_liftAlgebra K Ω
  have : Algebra.IsAlgebraic (RatFunc K) Ω := .extendScalars (RatFunc.algebraMap_injective K)
  let L := IntermediateField.adjoin (RatFunc K) (s : Set Ω)
  have : FiniteDimensional (RatFunc K) L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (RatFunc K) L
  replace hθ := congrArg IntermediateField.lift hθ
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at hθ
  obtain ⟨d, hd, hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K[X]) (θ : Ω)).exists_integral_multiple
  refine ⟨d • (θ : Ω), _, minpoly.monic hi, minpoly.aeval K[X] _,
    fun e e' h he x hx => ?_⟩
  have poly (p : K[X]) : e (algebraMap _ _ p) = e' (algebraMap _ _ p) := RingHom.congr_fun h p
  refine RingHom.eqOn_field_closure (s := Set.range (algebraMap (RatFunc K) Ω) ∪ {(θ : Ω)}) ?_
    (hθ.ge (IntermediateField.subset_adjoin _ _ hx))
  rintro _ (⟨f, rfl⟩ | rfl)
  · obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective K[X] f
    simp [← IsScalarTower.algebraMap_apply, poly]
  · simpa [Algebra.smul_def, poly, hd] using he

variable [IsAlgClosed k] [CharZero k]

theorem exists_isDecomposition {a : K} (hV : LiesOver V (some (algebraMap K k a))) (σ : k ≃ₐ[K] k) :
    ∃ e, IsDecomposition V σ e := by
  obtain ⟨e, he⟩ := Line.exists_semilinear_equiv Ω σ.toRingEquiv
  obtain ⟨δ, hδ⟩ := hV.exists_smul_eq (he.liesOver_comap (V := V) (by simpa using hV))
  exact ⟨δ.toRingEquiv.trans e, fun p => by simpa using he p,
    fun x => by simpa [mem_smul_iff] using (SetLike.ext_iff.1 hδ (δ x)).symm⟩

theorem exists_rational_root [IsGalois K k] {a : K} (hV : LiesOver V (some (algebraMap K k a))) {x : Ω}
    (hx : IsIntegral k[X] x) (fixed : ∀ (σ : k ≃ₐ[K] k) e, IsDecomposition V σ e → e x = x) :
    ∃ b : K, (minpoly k[X] x).evalEval (algebraMap K k a) (algebraMap K k b) = 0 := by
  obtain ⟨c, root, hc⟩ := exists_residue hV (minpoly.monic hx) (minpoly.aeval _ _)
  obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) c).2 fun σ => by
    obtain ⟨e, he⟩ := exists_isDecomposition hV σ
    have hσ := hc
    rw [← show V.comap (e : Ω →+* Ω) = V from SetLike.ext he.mem_iff, valuation_comap_lt_one_iff, map_sub,
      he.semilinear] at hσ
    simpa [sub_eq_zero] using (hV.valuation_lt_one (C (σ c) - C c)).1
      (by simpa [fixed σ e he] using V.valuation.map_sub_lt hc hσ)
  exact ⟨b, root⟩

variable [NumberField K] [IsAlgClosure K k]

variable (K k) in
theorem infinite_fixed_polynomial (h : HilbertIrreducibility) (T : Finset Ω) (hT : ∀ x ∈ T, IsIntegral k[X] x) :
    Set.Infinite {a : K | ∀ V, LiesOver V (some (algebraMap K k a)) → ∀ x ∈ T,
      (∀ (σ : k ≃ₐ[K] k) e, IsDecomposition V σ e → e x = x) → x ∈ (algebraMap k[X] Ω).range} := by
  classical
  refine (infinite_no_root K h ((T.filter (· ∉ (algebraMap k[X] Ω).range)).image (minpoly k[X]))
    (Finset.forall_mem_image.2 fun x hx => ?_)).mono fun a ha V hV x hx fixed => by_contra fun hn => ?_
  · obtain ⟨hx, hn⟩ := Finset.mem_filter.1 hx
    exact ⟨minpoly.monic (hT x hx), minpoly.irreducible (hT x hx), (minpoly.two_le_natDegree_iff (hT x hx)).2 hn⟩
  · obtain ⟨b, hb⟩ := exists_rational_root hV (hT x hx) fixed
    exact ha b _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hn⟩)) hb

theorem infinite_orbit (h : HilbertIrreducibility) {f : K[X][X]} (hf : f.Monic) {θ : Ω}
    (hθ : f.eval₂ (ofPolynomial K k Ω) θ = 0) :
    Set.Infinite {a : K | ∀ V, LiesOver V (some (algebraMap K k a)) → ∀ γ : Ω ≃ₐ[RatFunc k] Ω,
      ∃ (σ : k ≃ₐ[K] k) (e : _), IsDecomposition V σ e ∧ e θ = γ θ} := by
  classical
  let R := (f.map (ofPolynomial K k Ω)).roots.toFinset
  have hR (y) : y ∈ R ↔ f.eval₂ (ofPolynomial K k Ω) y = 0 := by simp [R, (hf.map _).ne_zero, eval_map]
  refine (infinite_fixed_polynomial K k h (R.powerset.biUnion fun I => (∏ y ∈ I, (X - C y)).coeffs)
    fun c hc => ?_).mono fun a ha V hV γ => ?_
  · obtain ⟨I, hI, hc⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    have : ∏ y ∈ I, (X - C y) ∈ liftsRing (algebraMap (integralClosure k[X] Ω) Ω) := prod_mem fun y hy => by
      have integral : y ∈ integralClosure k[X] Ω := ⟨f.map (mapRingHom (algebraMap K k)), hf.map _,
        (eval₂_map ..).trans ((hR y).1 (Finset.mem_powerset.1 hI hy))⟩
      exact ⟨X - C ⟨y, integral⟩, by simp⟩
    obtain ⟨P, hP⟩ := this
    rw [← hP, coe_mapRingHom, coeff_map]
    exact (P.coeff n).2
  let I := R.filter fun y => ∃ (σ : k ≃ₐ[K] k) (e : _), IsDecomposition V σ e ∧ e θ = y
  have hI (y) : y ∈ I ↔ ∃ (σ : k ≃ₐ[K] k) (e : _), IsDecomposition V σ e ∧ e θ = y := by
    refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
    rintro ⟨σ, e, he, rfl⟩
    have := hom_eval₂ f (ofPolynomial K k Ω) (e : Ω →+* Ω) θ
    rw [he.comp_ofPolynomial, hθ, map_zero] at this
    exact (hR _).2 this.symm
  refine (hI _).1 ((mapsTo_iff_coeffs (γ : Ω →+* Ω) I).2 (fun c hc => ?_) θ ((hI θ).2 ⟨1, 1, .one, rfl⟩))
  obtain ⟨p, rfl⟩ := ha V hV c (Finset.mem_biUnion.2 ⟨I, Finset.mem_powerset.2 (Finset.filter_subset ..), hc⟩)
    fun σ e he => (mapsTo_iff_coeffs (e : Ω →+* Ω) I).1 (fun y hy => by
      obtain ⟨σ', e', he', rfl⟩ := (hI y).1 hy
      exact (hI _).2 ⟨_, _, he.mul he', rfl⟩) c hc
  exact apply_algebraMap γ p

end Hilbert

theorem hilbertStep_of (h : HilbertIrreducibility) : HilbertStep := fun K _ _ s => by
  obtain ⟨θ, f, monic, hθ, primitive⟩ := Hilbert.exists_primitive K (AlgebraicClosure K) s
  refine (Hilbert.infinite_orbit h monic hθ).mono fun a ha => ?_
  obtain ⟨V, hV⟩ := exists_liesOver (Ω := LineField K) (some (algebraMap K (AlgebraicClosure K) a))
  refine ⟨V, hV, fun γ => ?_⟩
  obtain ⟨σ, e, he, eq⟩ := ha V hV γ
  exact ⟨σ, e, he.semilinear, he.mem_iff, primitive e γ
    (he.comp_ofPolynomial.trans (RingHom.ext fun _ => (apply_algebraMap γ _).symm)) eq⟩

end MainClauses.AnabelianReciprocity.Tower.Example
