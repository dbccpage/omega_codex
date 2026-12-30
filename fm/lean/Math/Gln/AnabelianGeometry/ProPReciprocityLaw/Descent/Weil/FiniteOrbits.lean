import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Weierstrass

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent.Weil
open Filter MulAction Module WithZero IntermediateField Forms.Rigidity Forms.Moduli
open scoped Pointwise

variable {G : Type} [Group G]

variable (G) in
def finiteIndex : Filter G where
  sets := {s | ∃ H : Subgroup G, H.FiniteIndex ∧ ↑H ⊆ s}
  univ_sets := ⟨⊤, inferInstance, Set.subset_univ _⟩
  sets_of_superset := fun ⟨H, hH, h⟩ le => ⟨H, hH, h.trans le⟩
  inter_sets := fun ⟨H, _, h⟩ ⟨H', _, h'⟩ => ⟨H ⊓ H', inferInstance, Set.inter_subset_inter h h'⟩

section
variable {α : Type} [MulAction G α] {a : α}

theorem eventually_smul_eq {S : Set α} (hS : S.Finite) (h : ∀ᶠ g in finiteIndex G, g • a ∈ S) :
    ∀ᶠ g in finiteIndex G, g • a = a := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨(stabilizer H a).map H.subtype, ⟨?_⟩, fun _ ⟨g, hg, e⟩ => e ▸ hg⟩
  rw [Subgroup.index_map_subtype, index_stabilizer]
  exact mul_ne_zero (Set.ncard_ne_zero_of_mem (mem_orbit_self a)
    (hS.subset (Set.range_subset_iff.2 fun g => h g.2))) hH.index_ne_zero

theorem eventually_smul_eq_iff : (∀ᶠ g in finiteIndex G, g • a = a) ↔ (orbit G a).Finite :=
  ⟨fun ⟨H, _, h⟩ => Set.finite_of_ncard_ne_zero <|
    index_stabilizer G a ▸ (Subgroup.finiteIndex_of_le (H := H) (K := stabilizer G a) h).index_ne_zero,
    fun h => eventually_smul_eq h (.of_forall (mem_orbit a))⟩

end

variable {k₀ k B F : Type} [Field k₀] [Field k] [Field B] [Field F] [MulSemiringAction G F] {x : F}

variable (G F) in
def finiteOrbits : Subfield F where
  carrier := {x | ∀ᶠ g in finiteIndex G, g • x = x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := (hx.out.and hy.out).mono fun g h => by rw [smul_add, h.1, h.2]
  mul_mem' hx hy := (hx.out.and hy.out).mono fun g h => by rw [smul_mul', h.1, h.2]
  neg_mem' hx := hx.out.mono fun g h => by rw [smul_neg, h]
  inv_mem' _ hx := hx.out.mono fun g h => by rw [smul_inv'', h]

theorem mem_finiteOrbits : x ∈ finiteOrbits G F ↔ ∀ᶠ g in finiteIndex G, g • x = x := .rfl

instance instIsInvariantSubfieldFiniteOrbits : IsInvariantSubfield G (finiteOrbits G F) :=
  ⟨fun g x h => by rwa [mem_finiteOrbits, eventually_smul_eq_iff, orbit_smul, ← eventually_smul_eq_iff]⟩

theorem mem_finiteOrbits_of_pow {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ finiteOrbits G F) : x ∈ finiteOrbits G F :=
  eventually_smul_eq (Polynomial.nthRootsFinset n (x ^ n)).finite_toSet <| Eventually.mono h fun g h =>
    (Polynomial.mem_nthRootsFinset hn _).2 (by rwa [← smul_pow'])

theorem exists_ringEquiv_add_one [IsAlgClosed k₀] [IsAlgClosed k] (ι : k₀ →+* k) {c : k} (hc : c ∉ Set.range ι) :
    ∃ σ : k ≃+* k, (∀ a, σ (ι a) = ι a) ∧ σ c = c + 1 := by
  let _ := ι.toAlgebra
  obtain ⟨s, hcs, hs⟩ := exists_isTranscendenceBasis_superset (R := k₀) (s := {c})
    (algebraicIndependent_unique_type_iff.2 (transcendental_iff_notMem_range.2 hc))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let t : MvPolynomial s k₀ ≃ₐ[k₀] MvPolynomial s k₀ := .ofAlgHom (MvPolynomial.aeval fun i => .X i + 1)
    (MvPolynomial.aeval fun i => .X i - 1) (by ext : 1; simp) (by ext : 1; simp)
  let e := hs.1.aevalEquiv
  obtain ⟨σ, hσ⟩ : ∃ σ : k ≃+* k, ∀ q, σ (MvPolynomial.aeval Subtype.val q) = MvPolynomial.aeval Subtype.val (t q) :=
    ⟨IsAlgClosure.equivOfEquiv k k (e.symm.trans (t.trans e)).toRingEquiv, fun q => by
      rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap]
      exact congrArg (fun q => algebraMap _ k (e (t q))) (e.symm_apply_apply q)⟩
  exact ⟨σ, fun a => by simpa [t, RingHom.algebraMap_toAlgebra] using hσ (.C a), by simpa [t] using hσ (.X ⟨c, hcs rfl⟩)⟩

theorem smul_ne_add_one [CharZero F] (hx : x ∈ finiteOrbits G F) (g : G) : g • x ≠ x + 1 := fun h =>
  Set.infinite_of_injective_forall_mem (s := orbit G x) ((add_right_injective x).comp Nat.cast_injective)
    (fun n => ⟨g ^ n, by induction n <;> simp_all [pow_succ, mul_smul, add_assoc]⟩) (eventually_smul_eq_iff.1 hx)

variable [Algebra k F] [MulSemiringAction G k] [SMulDistribClass G k F]

theorem linearIndependent [Algebra k₀ k] [Algebra k₀ F] [IsScalarTower k₀ k F]
    (hk : ∀ c ∈ finiteOrbits G k, c ∈ Set.range (algebraMap k₀ k)) {I : Type} {y : I → F}
    (hy : ∀ i, y i ∈ finiteOrbits G F) (h : LinearIndependent k₀ y) : LinearIndependent k y := by
  classical
  refine linearIndependent_iff_finset_linearIndependent.2 fun s => show LinearIndepOn k y s from ?_
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert]
    refine ih.insert fun mem => h.notMem_span_image (s := s) ha ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' k).1 mem
    refine hc ▸ sum_mem fun i hi => ?_
    obtain ⟨b, hb⟩ := hk (c i) <| mem_finiteOrbits.2 <| by
      filter_upwards [hy a, s.eventually_all.2 fun i _ => hy i] with g ha hs
      refine linearIndepOn_finset_iffₛ.1 ih (g • c ·) c ?_ i hi
      rw [hc, ← ha, ← hc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [smul_distrib_smul, hs i hi]
    rw [← hb, algebraMap_smul]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem trdeg_le [Algebra k₀ B] {ι : k₀ →+* k} {ε : B →+* F} (hι : ∀ c, ε (algebraMap k₀ B c) = algebraMap k F (ι c))
    (hk : ∀ c ∈ finiteOrbits G k, c ∈ Set.range ι) (hε : ∀ b, ε b ∈ finiteOrbits G F) :
    Algebra.trdeg k₀ B ≤ Algebra.trdeg k F := by
  algebraize [ι, (algebraMap k F).comp ι]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k₀ B
  let φ : MvPolynomial s k₀ →ₐ[k₀] F := AlgHom.comp ⟨ε, hι⟩ (MvPolynomial.aeval Subtype.val)
  have h := linearIndependent (G := G) (k := k) hk (y := φ ∘ MvPolynomial.basisMonomials s k₀) (fun _ => hε _)
    ((MvPolynomial.basisMonomials s k₀).linearIndependent.map_injOn φ.toLinearMap (ε.injective.comp hs.1).injOn)
  refine hs.cardinalMk_eq_trdeg ▸ AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i : s => ε i) ?_
  refine LinearMap.injective_of_linearIndependent (f := (MvPolynomial.aeval (R := k) fun i : s => ε i).toLinearMap)
    (MvPolynomial.basisMonomials s k).span_eq ?_
  simpa [φ, Function.comp_def, MvPolynomial.aeval_monomial, map_finsuppProd] using h

variable [IsFunctionField k F]

theorem isFunctionField_of_isConstantExtension [IsAlgClosed k₀] [Algebra k₀ B] {ι : k₀ →+* k} {ε : B →+* F}
    (h : IsConstantExtension ι ε) (hB : Algebra.trdeg k₀ B ≤ 1) : IsFunctionField k₀ B := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset B, ⊤ ≤ adjoin k (ε '' s) := by
    obtain ⟨t, ht⟩ := fg_top_iff.2 ((isFunctionField_iff k F).1 ‹_›).1
    have (f : F) : ∃ s : Finset B, f ∈ adjoin k (ε '' s) := by
      obtain ⟨T, hT, hf⟩ := exists_finset_of_mem_adjoin (h.adjoin_eq.ge (mem_top (x := f)))
      obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ.symm ▸ hT)
      exact ⟨s, by simpa using hf⟩
    choose s hs using this
    exact ⟨t.biUnion s, ht ▸ adjoin_le_iff.2 fun f hf =>
      adjoin.mono _ _ _ (Set.image_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem s hf))) (hs f)⟩
  obtain ⟨L, fg, le⟩ : ∃ L : IntermediateField k₀ B, L.FG ∧ (s : Set B) ⊆ L := ⟨_, ⟨s, rfl⟩, subset_adjoin _ _⟩
  algebraize [ι, ε, (algebraMap k F).comp ι]
  have : IsScalarTower k₀ B F := .of_algebraMap_eq fun c => (h.map_const c).symm
  have hL : IsConstantExtension ι (algebraMap L F) := ⟨h.map_const,
    top_unique (hs.trans (adjoin.mono _ _ _ fun _ ⟨b, hb, e⟩ => ⟨⟨b, le hb⟩, e⟩))⟩
  obtain ⟨x, hx⟩ := hL.exists_transcendental
  have : Algebra.Transcendental k₀ L := ⟨x, fun a => hx (a.algebraMap.tower_top k)⟩
  have one : Algebra.trdeg k₀ L = 1 :=
    ((trdeg_le_of_injective L.val L.val.injective).trans hB).antisymm (Cardinal.one_le_iff_pos.2 (trdeg_pos k₀ L))
  have := (isFunctionField_iff k₀ L).2 ⟨essFiniteType_iff.2 fg, one⟩
  have : Algebra.IsAlgebraic L B := trdeg_eq_zero_iff.1 <| by
    rw [← trdeg_add_eq k₀ L, one, add_comm] at hB
    exact nonpos_iff_eq_zero.1 (Cardinal.add_one_le_add_one_iff.1 (by rwa [zero_add]))
  have : FiniteDimensional L B := .of_surjective (Algebra.linearMap L B) fun b =>
    (Forms.Prym.ConstantExtension.exists_eq_of_isIntegral k₀ hL.adjoin_eq
      (Algebra.IsIntegral.isIntegral (R := L) b).algebraMap).imp fun _ e => ε.injective e
  exact .of_finite k₀ L B

variable [IsAlgClosed k] [CharZero k]

variable (k F) in
theorem exists_placeEquiv (g : G) :
    ∃ e : Place k F ≃ Place k F, ∀ v f, (e v).ord (g • f) = v.ord f :=
  (IsConstantExtension.of_surjective (σ := MulSemiringAction.toRingHom G k g) (ε := MulSemiringAction.toRingHom G F g)
    (fun c => (algebraMap.smul' g c F).symm) (MulAction.surjective g)).exists_placeEquiv (MulAction.surjective g)

theorem functions_subset_finiteOrbits : Weierstrass.functions k F ⊆ finiteOrbits G F := by
  rintro f ⟨⟨v, h⟩, h₀, h₁⟩
  refine eventually_smul_eq (Weierstrass.functions_finite k F) (.of_forall fun g => ?_)
  obtain ⟨e, he⟩ := exists_placeEquiv k F g
  have branch {c} (h : c ∈ finiteBranchValues k f) : g • c ∈ finiteBranchValues k (g • f) :=
    h.elim fun v hv => ⟨e v, by rwa [algebraMap.smul', ← smul_sub, he]⟩
  have regular (f : F) : (∀ w ≠ e v, 0 ≤ w.ord (g • f)) ↔ ∀ w ≠ v, 0 ≤ w.ord f := by
    rw [e.surjective.forall]
    simp [he]
  refine ⟨⟨e v, he v f ▸ h.pole, he v f ▸ h.le_ord, (regular f).2 h.regular,
    (MulAction.surjective g).forall.2 fun u le hu => ?_⟩, by simpa using branch h₀, by simpa using branch h₁⟩
  obtain ⟨a, b, rfl⟩ := h.exists_affine u (by rwa [he, he] at le) ((regular u).1 hu)
  exact ⟨g • a, g • b, by simp [algebraMap.smul']⟩

theorem eventually_valuation_smul (hx : x ∈ finiteOrbits G F) {v : Place k F} (hv : v.ord x ≠ 0) :
    ∀ᶠ g in finiteIndex G, ∀ f : F, v.valuation (g • f) = v.valuation f := by
  choose e he using exists_placeEquiv (G := G) k F
  have ring (g) : (e g v).ring = g • v.ring := SetLike.ext <| (MulAction.surjective g).forall.2 fun f => by
    rw [ValuationSubring.smul_mem_pointwise_smul_iff, ← Place.ord_nonneg_iff, he, Place.ord_nonneg_iff]
  filter_upwards [eventually_smul_eq ((Place.finite_ord_ne_zero k x).image Place.ring) <|
    Eventually.mono hx fun g h => ⟨e g v, by rwa [← he g, h] at hv, ring g⟩] with g hg f
  obtain rfl | hf := eq_or_ne f 0
  · rw [smul_zero]
  rw [v.valuation_eq_exp hf, ← he g, Place.ext ((ring g).trans hg), v.valuation_eq_exp ((smul_ne_zero_iff_ne g).2 hf)]

variable (hx : x ∈ finiteOrbits G F) (tr : Transcendental k x)
include hx tr

theorem frequently_valuation_smul : ∃ᶠ v : Place k F in cofinite,
    ∀ᶠ g in finiteIndex G, ∀ f : F, v.valuation (g • f) = v.valuation f := by
  refine frequently_cofinite_iff_infinite.2 <| .of_image (·.eval x) <|
    Set.infinite_of_injective_forall_mem Nat.cast_injective fun n => ?_
  obtain ⟨v, hv⟩ := Place.exists_notMem (k := k) (x := (x - n)⁻¹) fun h =>
    tr (by simpa using h.inv.add (isAlgebraic_natCast n))
  rw [← v.ord_nonneg_iff, v.ord_inv, neg_nonneg, not_le] at hv
  refine ⟨v, eventually_valuation_smul (sub_mem hx (natCast_mem _ n)) hv.ne', (v.eval_eq_iff ?_).2 ?_⟩
  · simpa using add_mem (v.ord_nonneg_iff.1 hv.le) (natCast_mem v.ring n)
  · rw [map_natCast, v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero hv.ne'), ← exp_zero, exp_lt_exp]
    omega

variable {V : Submodule k F} [FiniteDimensional k V] (hV : ∀ᶠ g in finiteIndex G, ∀ f ∈ V, g • f ∈ V)
include hV

theorem exists_hyperplane {u : F} (hu : u ∈ V) (h₀ : u ≠ 0) :
    ∃ W < V, (∀ᶠ g in finiteIndex G, ∀ f ∈ W, g • f ∈ W) ∧ (∀ f ∈ V, ∃ c : k, f - c • u ∈ W) ∧
      ∃ f ∈ V, f ≠ 0 ∧ ∀ᶠ g in finiteIndex G, g • f - f ∈ W := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional k V›
  have zero (f : F) := eventually_cofinite.2 (Place.finite_ord_ne_zero k f)
  obtain ⟨v, hv, unit, regular⟩ := ((frequently_valuation_smul hx tr).and_eventually
    ((zero u).and (s.eventually_all.2 fun f _ => zero f))).exists
  replace unit : v.valuation u = exp (-1 + 1) := by rw [v.valuation_eq_exp h₀, unit]; rfl
  have le : V ≤ v.stalk 0 := hs ▸ Submodule.span_le.2 fun f hf => Place.mem_stalk_of_le (by simp [regular f hf])
  obtain ⟨c, hc⟩ := Place.exists_sub_smul_mem_stalk unit (Place.mem_stalk_zero.2 v.ring.one_mem)
  refine ⟨V ⊓ v.stalk (-1), inf_lt_left.2 fun h => (Place.mem_stalk_iff_lt.1 (h hu)).ne unit, ?_, fun f hf => ?_,
    c • u, V.smul_mem c hu, fun h => by simp [h, Place.mem_stalk_iff_lt] at hc, ?_⟩
  · filter_upwards [hV, hv] with g hV hv f hf using ⟨hV f hf.1, (hv f).trans_le hf.2⟩
  · exact (Place.exists_sub_smul_mem_stalk unit (le hf)).imp fun c hc => ⟨sub_mem hf (V.smul_mem c hu), hc⟩
  · filter_upwards [hV, hv] with g hV hv
    refine ⟨sub_mem (hV _ (V.smul_mem c hu)) (V.smul_mem c hu), ?_⟩
    simpa [smul_sub] using sub_mem hc (Place.mem_stalk.2 ((hv _).trans_le hc))

theorem exists_mem_finiteOrbits (h : V ≠ ⊥) : ∃ f ∈ V, f ≠ 0 ∧ f ∈ finiteOrbits G F := by
  induction hn : finrank k V using Nat.strong_induction_on generalizing V with | _ n ih
  obtain ⟨u, hu, h₀⟩ := V.ne_bot_iff.1 h
  obtain ⟨W, lt, hW, -, f, hf, h₀, fixed⟩ := exists_hyperplane hx tr hV hu h₀
  obtain rfl | ne := eq_or_ne W ⊥
  · exact ⟨f, hf, h₀, fixed.mono fun _ => sub_eq_zero.1⟩
  have := Submodule.finiteDimensional_of_le lt.le
  exact (ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt lt) hW ne rfl).imp fun _ h => ⟨lt.le h.1, h.2⟩

theorem subset_adjoin_finiteOrbits : ∀ f ∈ V, f ∈ adjoin k (finiteOrbits G F : Set F) := by
  induction hn : finrank k V using Nat.strong_induction_on generalizing V with | _ n ih
  obtain rfl | ne := eq_or_ne V ⊥
  · simp
  obtain ⟨u, hu, h₀, fixed⟩ := exists_mem_finiteOrbits hx tr hV ne
  obtain ⟨W, lt, hW, h, -⟩ := exists_hyperplane hx tr hV hu h₀
  have := Submodule.finiteDimensional_of_le lt.le
  refine fun f hf => (h f hf).elim fun c hc => sub_add_cancel f (c • u) ▸ ?_
  exact add_mem (ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt lt) hW rfl _ hc) (smul_mem _ (subset_adjoin k _ fixed))

omit hV in
theorem adjoin_finiteOrbits : adjoin k (finiteOrbits G F : Set F) = ⊤ := by
  have mem (n : ℕ) := subset_adjoin_finiteOrbits hx tr (V := sections (n • (principalDivisor k x)⁻)) <|
    Eventually.mono hx fun g hg f hf => by
      obtain ⟨e, he⟩ := exists_placeEquiv k F g
      refine mem_sections.2 ((mem_sections.1 hf).imp (by simp +contextual) fun h => e.surjective.forall.2 fun v => ?_)
      have same : (e v).ord x = v.ord x := by rw [← he v, hg]
      simpa only [Finsupp.smul_apply, negPart_principalDivisor_apply, he, same] using h v
  refine top_unique fun f _ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((principalDivisor k f)⁻.degree + genus k F)
  obtain ⟨u, hu, h₀⟩ := (sections (n • (principalDivisor k x)⁻ - (principalDivisor k f)⁻)).ne_bot_iff.1 fun h => by
    have rr := riemannRoch tr (n • (principalDivisor k x)⁻ - (principalDivisor k f)⁻)
    rw [h, finrank_bot, map_sub, map_nsmul, degree_negPart_principalDivisor tr, nsmul_eq_mul] at rr
    have := IsFunctionField.finiteDimensional_adjoin tr
    have : (n : ℤ) ≤ n * finrank k⟮x⟯ F := mod_cast Nat.le_mul_of_pos_right n finrank_pos
    omega
  rw [← mul_div_cancel_left₀ f h₀]
  exact div_mem (mem n _ (by simpa using mul_mem_sections hu (mem_sections_negPart f)))
    (mem n _ (sections_mono (sub_le_self _ (negPart_nonneg _)) hu))

end MainClauses.AnabelianReciprocity.ProP.Descent.Weil
