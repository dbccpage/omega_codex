import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.BB
open scoped IntermediateField Classical Cardinal
open Module

section groups
variable {F L F' L' : Type} [Field F] [Field L] [Field F'] [Field L'] [Algebra F L] [Algebra F' L']

theorem pf [IsGalois F L] : Pf (L ≃ₐ[F] L) := { krullTopology_t2 (K := F) (L := L) with }

theorem continuous_res [Algebra.IsAlgebraic F' L'] (u : L →+* L') (f : (L' ≃ₐ[F'] L') →* (L ≃ₐ[F] L))
    (hf : ∀ σ x, u (f σ x) = σ (u x)) : Continuous f := by
  refine continuous_of_continuousAt_one f fun s hs => ?_
  rw [map_one] at hs
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff F L s).1 hs
  let b := Module.finBasis F E
  have : FiniteDimensional F' (IntermediateField.adjoin F' (Set.range fun j => u (b j))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine (krullTopology_mem_nhds_one_iff F' L' _).2 ⟨_, this, fun σ hσ => hs ?_⟩
  have h (j) : f σ (b j) = b j := u.injective ((hf σ _).trans
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)))
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have := b.ext (f₁ := (f σ).toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) h
  exact LinearMap.congr_fun this ⟨x, hx⟩

theorem exists_res [Normal F L] (i : F →+* F') (u : L →+* L') (hu : u.comp (algebraMap F L) = (algebraMap F' L').comp i) :
    ∃ f : (L' ≃ₐ[F'] L') →* (L ≃ₐ[F] L), ∀ σ x, u (f σ x) = σ (u x) := by
  let := i.toAlgebra
  let := u.toAlgebra
  let := (u.comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F F' L' := .of_algebraMap_eq fun x => RingHom.congr_fun hu x
  have h (σ : L' ≃ₐ[F'] L') (x) : u ((σ.restrictScalars F).restrictNormal L x) = σ (u x) :=
    (σ.restrictScalars F).restrictNormal_commutes L x
  exact ⟨MonoidHom.mk' (fun σ => (σ.restrictScalars F).restrictNormal L) fun σ τ =>
    AlgEquiv.ext fun x => u.injective (by rw [AlgEquiv.mul_apply, h, h, h, AlgEquiv.mul_apply]), h⟩
end groups

theorem nonunits_comap {L L' : Type} [Field L] [Field L'] (u : L →+* L') (w : ValuationSubring L') (x : L) :
    x ∈ (w.comap u).nonunits ↔ u x ∈ w.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero, ValuationSubring.mem_comap]

section places
variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem const (a : L) (ha : IsAlgebraic k a) : a ∈ (algebraMap k L).range :=
  minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))

theorem trdeg_eq_one [Algebra.IsAlgebraic F L] (hF : IsCurve k F) : Algebra.trdeg k L = 1 := by
  obtain ⟨t, ht, hfin⟩ := hF.finite
  have h1 : IsTranscendenceBasis k ![t] := by
    refine (algebraicIndependent_iff_transcendental.2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    infer_instance
  have := (h1.algebraMap_comp (A := L)).cardinalMk_eq_trdeg
  simpa using this.symm

theorem curve [FiniteDimensional F L] (hF : IsCurve k F) : IsCurve k L := by
  obtain ⟨t, ht, hfin⟩ := hF.finite
  refine ⟨⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 ht, ?_⟩, const⟩
  have : FiniteDimensional k⟮t⟯ L := .trans k⟮t⟯ F L
  let e : k⟮t⟯ ≃ₐ[k] k⟮algebraMap F L t⟯ := (k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans
    (IntermediateField.equivOfEq (by rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl))
  exact Module.Finite.of_equiv_equiv e.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)

theorem value [Algebra.IsAlgebraic F L] (rr : RiemannRochStatement) (hF : IsCurve k F) {c : ValuationSubring L}
    (hc : IsPlace k (c.comap (algebraMap F L))) {x : L} (hx : x ∈ c) : ∃ a : k, x - algebraMap k L a ∈ c.nonunits := by
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : IsScalarTower k F⟮x⟯ L := .of_algebraMap_eq fun _ => rfl
  have hp : IsPlace k (c.comap (algebraMap F⟮x⟯ L)) := by
    refine ⟨fun e => hc.ne (eq_top_iff.2 fun y _ => ?_), fun a => ?_⟩
    · exact (SetLike.ext_iff.1 e (algebraMap F F⟮x⟯ y)).2 (ValuationSubring.mem_top _)
    · have := hc.mem a
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this ⊢
      exact this
  obtain ⟨a, ha⟩ := (rr k F⟮x⟯ (curve hF)).value ⟨_, hp⟩ (IntermediateField.AdjoinSimple.gen F x) hx
  rw [nonunits_comap, map_sub, ← IsScalarTower.algebraMap_apply] at ha
  exact ⟨a, ha⟩

theorem existsUnique_place [CharZero k] [Algebra.IsAlgebraic F L] (rr : RiemannRochStatement) (ce : ConstExt) (hF : IsCurve k F)
    {k' L' : Type} [Field k'] [Field L'] [Algebra k k'] [Algebra k' L'] {u : L →+* L'} (hu : IsConstExt k L k' L' u)
    {c : ValuationSubring L} (hc : IsPlace k (c.comap (algebraMap F L))) : ∃! w : Place k' L', w.1.comap u = c := by
  have hm (a : k) : algebraMap k L a ∈ c := by
    have := hc.mem a
    rwa [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this
  let j : k →+* IsLocalRing.ResidueField c := (IsLocalRing.residue c).comp ((algebraMap k L).codRestrict c hm)
  have key (x : c) (a : k) : IsLocalRing.residue c x = j a ↔ x.1 - algebraMap k L a ∈ c.nonunits := by
    rw [← sub_eq_zero, RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    rfl
  have hj : Function.Bijective j := ⟨j.injective, fun y => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ha⟩ := value rr hF hc x.2
    exact ⟨a, ((key x a).2 ha).symm⟩⟩
  let e := RingEquiv.ofBijective j hj
  let z : Red L k' := ⟨c, (algebraMap k k').comp (e.symm.toRingHom.comp (IsLocalRing.residue c)), fun x => by
    simp [IsLocalRing.residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]⟩
  obtain ⟨w, hw, huniq⟩ := (ce.disjoint k L k' L' u (trdeg_eq_one hF) const hu).2.2 z (.inl inferInstance) fun a =>
    ⟨hm a, congrArg (algebraMap k k') (e.symm_apply_apply a)⟩
  refine ⟨w, hw.1, fun w' hw' => huniq w' ⟨hw', ?_⟩⟩
  rintro x _ ⟨hx, rfl⟩
  have := (SetLike.ext_iff.1 (congrArg ValuationSubring.nonunits hw') _).2 ((key ⟨x, hx⟩ _).1 (e.apply_symm_apply _).symm)
  rw [nonunits_comap, map_sub, hu.comm] at this
  exact this
end places

section main
variable {k F L k' F' L' : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field L] [Field k'] [Field F'] [Field L']
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k k'] [Algebra k' F'] [Algebra F' L'] [Algebra k' L']
  [IsScalarTower k' F' L'] {i : F →+* F'} {u : L →+* L'}

theorem comm (hi : IsConstExt k F k' F' i) (hu : ∀ x, u (algebraMap F L x) = algebraMap F' L' (i x)) (a : k) :
    u (algebraMap k L a) = algebraMap k' L' (algebraMap k k' a) := by
  rw [IsScalarTower.algebraMap_apply k F L, hu, hi.comm, ← IsScalarTower.algebraMap_apply]

theorem free (hi : IsConstExt k F k' F' i) (hu : ∀ x, u (algebraMap F L x) = algebraMap F' L' (i x)) :
    ∃ t : F, Transcendental k' (u (algebraMap F L t)) := by
  obtain ⟨t, ht⟩ := hi.free
  exact ⟨t, by rw [hu]; exact (transcendental_algebraMap_iff (algebraMap F' L').injective).2 ht⟩

theorem mem_adjoin (hi : IsConstExt k F k' F' i) (hu : ∀ x, u (algebraMap F L x) = algebraMap F' L' (i x)) (y : F') :
    algebraMap F' L' y ∈ IntermediateField.adjoin k' (Set.range u) := by
  have : (⊤ : IntermediateField k' F') ≤ (IntermediateField.adjoin k' (Set.range u)).comap (IsScalarTower.toAlgHom k' F' L') := by
    rw [← hi.top, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact IntermediateField.subset_adjoin k' _ ⟨_, hu x⟩
  exact this IntermediateField.mem_top

theorem exists_lift [Algebra.IsAlgebraic F L] [Normal F' L'] (ce : ConstExt) (hF : IsCurve k F) (hi : IsConstExt k F k' F' i)
    (hu : ∀ x, u (algebraMap F L x) = algebraMap F' L' (i x)) (τ : L ≃ₐ[F] L) : ∃ σ : L' ≃ₐ[F'] L', ∀ x, u (τ x) = σ (u x) := by
  let M := IntermediateField.adjoin k' (Set.range u)
  let u' : L →+* M := u.codRestrict M fun x => IntermediateField.subset_adjoin k' _ ⟨x, rfl⟩
  obtain ⟨t, ht⟩ := free hi hu
  have hM : IsConstExt k L k' M u' := by
    refine ⟨fun a => Subtype.ext (comm hi hu a), ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap M L').injective).1 ht⟩, ?_⟩
    refine IntermediateField.lift_injective M ?_
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  obtain ⟨v, ⟨h1, h2⟩, -⟩ := (ce.disjoint k L k' M u' (trdeg_eq_one hF) const hM).2.1 L' (u.comp τ) (algebraMap k' L')
    (fun a => by rw [← comm hi hu a, IsScalarTower.algebraMap_apply k F L]; exact congrArg u (τ.commutes _))
    ⟨algebraMap F L t, by
      have e : (u.comp (τ : L →+* L)) (algebraMap F L t) = u (algebraMap F L t) := congrArg u (τ.commutes _)
      rw [e]
      intro h
      exact ht (h.of_ringHom_of_comp_eq (algebraMap k' L').rangeRestrictField (RingHom.id L')
        (algebraMap k' L').rangeRestrictField_bijective.2 (fun _ _ h => h) (RingHom.ext fun _ => rfl))⟩
  let := ((algebraMap F' L').codRestrict M (mem_adjoin hi hu)).toAlgebra
  have : IsScalarTower F' M L' := .of_algebraMap_eq fun _ => rfl
  have h3 (y : F') : v (algebraMap F' M y) = algebraMap F' L' y := by
    have hy : y ∈ (IntermediateField.adjoin k' (Set.range i)).toSubfield := by rw [hi.top]; trivial
    refine RingHom.eqOn_field_closure (f := v.comp (algebraMap F' M)) (g := algebraMap F' L') ?_ hy
    rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · have e : algebraMap F' M (algebraMap k' F' a) = algebraMap k' M a := Subtype.ext (IsScalarTower.algebraMap_apply k' F' L' a).symm
      rw [RingHom.comp_apply, e, ← IsScalarTower.algebraMap_apply]
      exact RingHom.congr_fun h2 a
    · have e : algebraMap F' M (i x) = u' (algebraMap F L x) := Subtype.ext (hu x).symm
      rw [RingHom.comp_apply, e, ← hu]
      exact (RingHom.congr_fun h1 _).trans (congrArg u (τ.commutes _))
  let v' : M →ₐ[F'] L' := { v with commutes' := h3 }
  exact ⟨AlgEquiv.ofBijective (v'.liftNormal L') (Algebra.IsAlgebraic.algHom_bijective _), fun x =>
    (RingHom.congr_fun h1 x).symm.trans (v'.liftNormal_commutes L' (u' x)).symm⟩

theorem isConstExt [IsGalois F' L'] (hi : IsConstExt k F k' F' i) (hu : ∀ x, u (algebraMap F L x) = algebraMap F' L' (i x))
    (h : ∀ σ : L' ≃ₐ[F'] L', (∀ x, σ (u x) = u x) → σ = 1) : IsConstExt k L k' L' u := by
  refine ⟨comm hi hu, (free hi hu).elim fun t ht => ⟨_, ht⟩, eq_top_iff.2 fun y _ => ?_⟩
  let N : IntermediateField F' L' := (IntermediateField.adjoin k' (Set.range u)).toSubfield.toIntermediateField (mem_adjoin hi hu)
  change y ∈ N
  rw [← InfiniteGalois.fixedField_fixingSubgroup N, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [h σ fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ (IntermediateField.subset_adjoin k' _ ⟨x, rfl⟩)]
  rfl

theorem map_cusps [Algebra.IsAlgebraic F L] (rr : RiemannRochStatement) (ce : ConstExt) (hF : IsCurve k F) {S : Set (ValuationSubring F)}
    (hS : ∀ v ∈ S, IsPlace k v) (hu : u.comp (algebraMap F L) = (algebraMap F' L').comp i) (hL : IsConstExt k L k' L' u)
    (f : (L' ≃ₐ[F'] L') →* (L ≃ₐ[F] L)) (hf : ∀ σ x, u (f σ x) = σ (u x)) (hs : Function.Surjective f) :
    Subgroup.map f '' cusps {w | IsPlace k' w ∧ w.comap i ∈ S} = cusps S := by
  have cc (c : ValuationSubring L') : (c.comap u).comap (algebraMap F L) = (c.comap (algebraMap F' L')).comap i := by
    rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap, hu]
  have key (c : ValuationSubring L') (h1 : IsPlace k' (c.comap (algebraMap F' L'))) (h2 : (c.comap (algebraMap F' L')).comap i ∈ S) :
      (stab F' c).map f = stab F (c.comap u) := by
    have pl (d : ValuationSubring L') (hd : ∀ y, algebraMap F' L' y ∈ d ↔ algebraMap F' L' y ∈ c) : IsPlace k' d :=
      ⟨fun e => h1.ne (eq_top_iff.2 fun y _ => (hd y).1 (e ▸ ValuationSubring.mem_top _)), fun a => by
        rw [IsScalarTower.algebraMap_apply k' F' L', hd]; exact h1.mem a⟩
    ext τ
    constructor
    · rintro ⟨σ, hσ, rfl⟩ x
      rw [ValuationSubring.mem_comap, hf]
      exact hσ _
    · intro hτ
      obtain ⟨σ, rfl⟩ := hs τ
      refine ⟨σ, fun x => ?_, rfl⟩
      have := (existsUnique_place rr ce hF hL (c := c.comap u) (cc c ▸ hS _ h2)).unique
        (y₁ := ⟨c.comap (σ : L' →+* L'), pl _ fun y => by simp⟩) (y₂ := ⟨c, pl _ fun _ => Iff.rfl⟩)
        (SetLike.ext fun y => by simpa [hf] using hτ y) rfl
      exact SetLike.ext_iff.1 (congrArg Subtype.val this) x
  ext I
  constructor
  · rintro ⟨_, ⟨c, ⟨h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨c.comap u, cc c ▸ h2, key c h1 h2⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨⟨w, hw⟩, rfl, -⟩ := existsUnique_place rr ce hF hL (hS _ hc)
    rw [cc] at hc
    have h1 : IsPlace k' (w.comap (algebraMap F' L')) :=
      ⟨fun e => (hS _ hc).ne (eq_top_iff.2 fun y _ => by rw [e]; exact ValuationSubring.mem_top _), fun a => by
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hw.mem a⟩
    exact ⟨_, ⟨w, ⟨h1, hc⟩, rfl⟩, key w h1 hc⟩

theorem genus_eq [IsAlgClosed k'] (hG : G) (hF : IsCurve k F) (hi : IsConstExt k F k' F' i) : genus k' F' = genus k F := by
  obtain ⟨t, y, A, hA, h⟩ := hG k F hF
  let ρ : Red k' k' := ⟨⊤, (⊤ : ValuationSubring k').subtype, fun x => by
    simp [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_top]⟩
  exact (h k' k' F' i ρ hi (fun x => ⟨⟨x, ValuationSubring.mem_top x⟩, rfl⟩) fun a ha =>
    ⟨algebraMap k k' a, (map_ne_zero _).2 fun e => hA (e ▸ ha), ValuationSubring.mem_top _, rfl⟩).1

theorem same_type [IsAlgClosed k'] (re : RiemannExistenceStatement) (rr : RiemannRochStatement) (ce : ConstExt) (hG : G) (hk : #k' ≤ 𝔠) (hF : IsCurve k F)
    {S : Set (ValuationSubring F)} (hfin : S.Finite) (hS : ∀ v ∈ S, IsPlace k v) (hi : IsConstExt k F k' F' i) :
    ∃ g r : ℕ, (∃ (a b : Fin g → FundamentalGroupOutside k F S) (c : Fin r → _), IsType a b c) ∧
      ∃ (a b : Fin g → FundamentalGroupOutside k' F' {w | IsPlace k' w ∧ w.comap i ∈ S}) (c : Fin r → _), IsType a b c := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  obtain ⟨g, hg, -⟩ := (rr k F hF).riemannRoch
  obtain ⟨r, s, hs, rfl⟩ := hfin.fin_param
  have ex (j) := existsUnique_place (L := F) rr ce hF hi (c := s j) (hS _ ⟨j, rfl⟩)
  choose s' hs' uniq using ex
  have e : {w | IsPlace k' w ∧ w.comap i ∈ Set.range s} = Set.range fun j => (s' j).1 := by
    ext w
    constructor
    · rintro ⟨hw, j, hj⟩
      exact ⟨j, (congrArg Subtype.val (uniq j ⟨w, hw⟩ hj.symm)).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(s' j).2, j, (hs' j).symm⟩
  rw [e]
  obtain ⟨a, b, c, h, -⟩ := re k F g r (fun j => ⟨s j, hS _ ⟨j, rfl⟩⟩) ((Cardinal.mk_le_of_injective (algebraMap k k').injective).trans hk)
    hF hg fun _ _ h => hs (congrArg Subtype.val h)
  obtain ⟨a', b', c', h', -⟩ := re k' F' g r s' hk (ce.curve k F k' F' i hF hi).1 ((genus_eq hG hF hi).trans hg)
    fun j j' h => hs (by rw [← hs' j, h, hs' j'])
  exact ⟨g, r, ⟨a, b, c, h⟩, a', b', c', h'⟩
end main

end BB

theorem change_of_constants_bijective (re : RiemannExistenceStatement) (q : Q) (hU : U) (ce : ConstExt) (hG : G) (rr : RiemannRochStatement) : B := by
  intro k F L k' F' L' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S i u hk hF hfin hS hi hL hL' hu
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  have := hU.galois k F L S hL
  have := hU.galois k' F' L' _ hL'
  have := hU.galois k F _ S ⟨AlgEquiv.refl⟩
  have := hU.galois k' F' _ {w | IsPlace k' w ∧ w.comap i ∈ S} ⟨AlgEquiv.refl⟩
  have hu' (x) : u (algebraMap F L x) = algebraMap F' L' (i x) := RingHom.congr_fun hu x
  obtain ⟨f, hf⟩ := BB.exists_res i u hu
  have hs : Function.Surjective f := fun τ => (BB.exists_lift ce hF hi hu' τ).imp fun σ h =>
    AlgEquiv.ext fun x => u.injective ((hf σ x).trans (h x).symm)
  have hinj : Function.Injective f := by
    obtain ⟨φ⟩ := hL
    obtain ⟨φ'⟩ := hL'
    obtain ⟨g, r, ⟨a, b, c, h⟩, a', b', c', h'⟩ := BB.same_type re rr ce hG hk hF hfin hS hi
    have : Pf (FundamentalGroupOutside k F S) := BB.pf
    have : Pf (FundamentalGroupOutside k' F' {w | IsPlace k' w ∧ w.comap i ∈ S}) := BB.pf
    have := q.hopf _ _ g r a' b' c' a b c (φ.autCongr.toMonoidHom.comp (f.comp φ'.autCongr.symm.toMonoidHom)) h' h
      (BB.continuous_res (φ'.toRingEquiv.toRingHom.comp (u.comp φ.symm.toRingEquiv.toRingHom)) _ fun σ x => by simp [hf])
      (φ.autCongr.surjective.comp (hs.comp φ'.autCongr.symm.surjective))
    exact (Function.Injective.of_comp (f := φ.autCongr) (g := f ∘ φ'.autCongr.symm) this).of_comp_right φ'.autCongr.symm.surjective
  have hc := BB.isConstExt hi hu' fun σ h => hinj (AlgEquiv.ext fun x => u.injective (by rw [hf, hf, h]; rfl))
  exact ⟨hc, MulEquiv.ofBijective f ⟨hinj, hs⟩, BB.continuous_res u f hf, hf, BB.map_cusps rr ce hF hS hu hc f hf hs⟩

end SectionsAndComplements.FunctionField₂
