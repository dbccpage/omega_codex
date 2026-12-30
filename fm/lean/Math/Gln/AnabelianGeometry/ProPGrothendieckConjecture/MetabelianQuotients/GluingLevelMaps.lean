import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.EquivariantMapExtension

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {k k' G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem mem_range_of_isAlgebraic_constantExtension {ι : k →+* k'} {T : BranchedGaloisCover k G} {U : BranchedGaloisCover k' G} [Algebra T.KK U.KK] (e : T.Ext ι U (algebraMap T.KK U.KK))
    {y : U.KK} (hy : IsAlgebraic T.KK y) : y ∈ Set.range (algebraMap T.KK U.KK) := by
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨n', hn'⟩ := U.curveCondition
  obtain ⟨x, -, -, ha⟩ := (finiteOrbitsTranscendenceOne_holds k G T.KK T.af T.lin).2.2 n hn
  obtain ⟨w, -, hw, -⟩ := (finiteOrbitsTranscendenceOne_holds k' G U.KK U.af U.lin).2.2 n' hn'
  have ht : Transcendental k' (algebraMap T.KK U.KK x) := fun hx => hw (by
    let L := algebraicClosure k' U.KK
    have hz : ∀ z, IsAlgebraic L (algebraMap T.KK U.KK z) := fun z =>
      isAlgebraic_subring_map_of_adjoin (k := k) _ L.toSubfield.toSubring x (fun c => by rw [e.cst]; exact L.algebraMap_mem _)
        (mem_algebraicClosure_iff.2 hx) ha z
    have hle : adjoin k' (Set.range (algebraMap T.KK U.KK)) ≤ L := by
      rw [adjoin_le_iff]
      rintro _ ⟨z, rfl⟩
      exact mem_algebraicClosure_iff.2 ((hz z).restrictScalars k')
    exact mem_algebraicClosure_iff.1 (hle (e.gen ▸ mem_top)))
  let K1 := algebraicClosure T.KK U.KK
  letI : Algebra k K1 := ((algebraMap T.KK K1).comp (algebraMap k T.KK)).toAlgebra
  haveI : IsScalarTower k T.KK K1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : T.KK →ₐ[k] K1 := IsScalarTower.toAlgHom k T.KK K1
  have hg : adjoin k' (algebraMap K1 U.KK '' j.fieldRange) = ⊤ := by
    rw [eq_top_iff, ← e.gen]
    refine adjoin.mono _ _ _ ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨j z, ⟨z, rfl⟩, rfl⟩
  have hal : Algebra.IsAlgebraic k⟮j x⟯ K1 := by
    haveI : Algebra.IsAlgebraic k⟮x⟯ K1 := Algebra.IsAlgebraic.trans k⟮x⟯ T.KK K1
    obtain ⟨f, hf⟩ := th_fac (algebraMap k⟮x⟯ K1) (algebraMap k⟮j x⟯ K1) fun z => by
      have : j z ∈ k⟮x⟯.map j := ⟨z, z.2, rfl⟩
      rw [adjoin_map, Set.image_singleton] at this
      exact ⟨⟨_, this⟩, rfl⟩
    exact Algebra.IsAlgebraic.ringHom_of_comp_eq f (RingHom.id K1) f.injective Function.surjective_id (RingHom.ext hf)
  have c := constantExtensionLinearDisjoint_holds₂ k k' ι K1 U.KK (algebraMap K1 U.KK) (j x) e.cst
    (by rw [eq_top_iff, ← hg]; exact adjoin.mono _ _ _ (Set.image_subset_range _ _)) hal ht
  obtain ⟨z, hz⟩ := ((constantExtension_subfield k k' ι _ _ _ c j.fieldRange).1 ⟨y, mem_algebraicClosure_iff.2 hy⟩).1 (hg ▸ mem_top)
  exact ⟨z, congrArg Subtype.val hz⟩
theorem exists_descent_of_unique_on_base {ι : k →+* k'} {T T' : BranchedGaloisCover k G} {U U' : BranchedGaloisCover k' G} {J : T.KK →+* U.KK} {J' : T'.KK →+* U'.KK}
    (e : T.Ext ι U J) (e' : T'.Ext ι U' J') {N : Subgroup G} {θ : fx k' U'.af N →ₐ[k'] U.KK} (h : IsEquivariantOnFixedField k' G U U' N θ)
    (hu : ∀ θ', IsEquivariantOnFixedField k' G U U' N θ' → ∀ z, z.1 ∈ fx k' U'.af ⊤ → θ z = θ' z) : ∃ θ0, IsEquivariantOnFixedField k G T T' N θ0 := by
  obtain ⟨I, c, hI⟩ := exists_constant_extension_fixedField e' N
  have hg := glu_holds₂ k k' G
  have h1 : ∀ z : fx k T'.af N, z.1 ∈ fx k T'.af ⊤ → θ (I z) ∈ Set.range J := fun z hz => by
    refine (hg ι T T U U J J e e).2.1 _ fun σ τ ho hJ => ?_
    have hσ : ∀ c, ι c = σ (ι c) := fun c => (algebraMap k' U.KK).injective (by rw [← ho.1, ← e.cst, hJ])
    obtain ⟨τ', a1, a2, a3⟩ := th_up hg e' e' (RingHom.id _) σ (fun _ => rfl) hσ (fun _ _ => rfl)
    obtain ⟨r, hr⟩ := th_fac (τ'.comp (algebraMap (fx k' U'.af N) U'.KK)) (algebraMap (fx k' U'.af N) U'.KK) fun y =>
      ⟨⟨τ' y, ((ga_holds₂ k' G U').1 _ _).2 fun d hd => by rw [← a3, ((ga_holds₂ k' G U').1 _ _).1 y.2 d hd]⟩, rfl⟩
    replace hr : ∀ y, (r y).1 = τ' y.1 := hr
    let φ : fx k' U'.af N →ₐ[k'] U.KK := ⟨(τ.symm : U.KK →+* U.KK).comp ((θ : _ →+* U.KK).comp r), fun c => by
      have : r (algebraMap k' _ c) = algebraMap k' _ (σ c) := Subtype.ext (by rw [hr]; exact a2 c)
      change τ.symm (θ (r (algebraMap k' _ c))) = _
      rw [this, θ.commutes, ← ho.1, RingEquiv.symm_apply_apply]⟩
    have hφ : ∀ y, τ (φ y) = θ (r y) := fun y => τ.apply_symm_apply _
    have := hu φ (fun d y y' hy => τ.injective (by
      rw [hφ, ho.2.1, hφ]; exact h d _ _ (by rw [hr, hr, hy, a3]))) (I z) (by rw [hI]; exact map_mem_fixedField_of_ext e' hz)
    have b : r (I z) = I z := Subtype.ext (by rw [hr, hI, a1]; rfl)
    conv_lhs => rw [this, hφ, b]
  obtain ⟨n, hn⟩ := T'.curveCondition
  obtain ⟨x, hx, -, ha⟩ := (finiteOrbitsTranscendenceOne_holds k G T'.KK T'.af T'.lin).2.2 n hn
  have l1 : k⟮x⟯ ≤ fx k T'.af ⊤ := adjoin_simple_le_iff.2 hx
  have l2 : k⟮x⟯ ≤ fx k T'.af N := fun z hz =>
    ((ga_holds₂ k G T').1 _ _).2 fun d _ => ((ga_holds₂ k G T').1 _ _).1 (l1 hz) d trivial
  obtain ⟨f, hf⟩ := th_fac (((θ : _ →+* U.KK).comp I).comp (inclusion l2 : k⟮x⟯ →+* _)) J fun z => h1 _ (l1 z.2)
  obtain ⟨θ0, h0⟩ := th_fac ((θ : _ →+* U.KK).comp I) J fun z => by
    letI := J.toAlgebra
    letI := (inclusion l2 : k⟮x⟯ →+* fx k T'.af N).toAlgebra
    have a : IsAlgebraic k⟮x⟯ z := IsAlgebraic.of_ringHom_of_comp_eq (RingHom.id k⟮x⟯) (algebraMap (fx k T'.af N) T'.KK)
      (ha.isAlgebraic _) Function.surjective_id Subtype.val_injective (RingHom.ext fun _ => rfl)
    exact mem_range_of_isAlgebraic_constantExtension e (a.ringHom_of_comp_eq f ((θ : fx k' U'.af N →+* U.KK).comp I) f.injective (RingHom.ext hf))
  replace h0 : ∀ z, J (θ0 z) = θ (I z) := h0
  refine ⟨⟨θ0, fun a => J.injective ?_⟩, fun d z z' hz => J.injective ?_⟩
  · show J (θ0 _) = _
    rw [h0, c.cst, θ.commutes, e.cst]
  · show J (θ0 _) = J (T.af d (θ0 _))
    rw [e.eqv, h0, h0]
    exact h d _ _ (by rw [hI, hI, hz, e'.eqv])
theorem exists_equivariant_of_compatible_level_maps {T T' : BranchedGaloisCover k G} {N : Subgroup G}
    (F : ∀ V : Subgroup G, N ≤ V → IsOpen (V : Set G) → (fx k T'.af V →ₐ[k] T.KK))
    (key : ∀ V V' h1 h2 h1' h2' d, (∀ v ∈ V, d * v * d⁻¹ ∈ V') → ∀ (z : fx k T'.af V) (z' : fx k T'.af V'),
      (z' : T'.KK) = T'.af d z → F V' h1' h2' z' = T.af d (F V h1 h2 z)) : ∃ θ, IsEquivariantOnFixedField k G T T' N θ := by
  have ga := (ga_holds₂ k G T').1
  have s1 : ∀ z : fx k T'.af N, N ≤ towerStabilizer T' z := fun z d hd => (ga _ _).1 z.2 d hd
  have s2 : ∀ (z : T'.KK) V, V ≤ towerStabilizer T' z → z ∈ fx k T'.af V := fun z V h => (ga _ _).2 fun d hd => h hd
  have s3 : ∀ z : T'.KK, IsOpen (towerStabilizer T' z : Set G) := fun z => T'.lin.2 z
  have s4 : ∀ (z : T'.KK) d, T'.af d z = z → d ∈ towerStabilizer T' z := fun z d h => h
  obtain ⟨f, hd⟩ : ∃ f : fx k T'.af N → T.KK, ∀ V h1 h2 d (z : fx k T'.af V) (z' : fx k T'.af N), z'.1 = T'.af d z.1 →
      f z' = T.af d (F V h1 h2 z) := by
    refine ⟨fun z => F (towerStabilizer T' z) (s1 z) (s3 _) ⟨z, s2 _ _ le_rfl⟩, fun V h1 h2 d z z' hz =>
      key V _ h1 h2 (s1 z') (s3 _) d (fun v hv => s4 _ _ ?_) z ⟨z', s2 _ _ le_rfl⟩ hz⟩
    rw [hz, ← branchedGaloisCover_action_mul, inv_mul_cancel_right, branchedGaloisCover_action_mul, (ga _ _).1 z.2 v hv]
  have hf : ∀ V h1 h2 (z : fx k T'.af V) (z' : fx k T'.af N), z'.1 = z.1 → f z' = F V h1 h2 z := fun V h1 h2 z z' hz => by
    rw [hd V h1 h2 1 z z' (by rw [map_one]; exact hz), map_one]; rfl
  have hc : ∀ c, f (algebraMap k _ c) = algebraMap k _ c := fun c => by
    rw [hf ⊤ le_top isOpen_univ (algebraMap k _ c) _
      (((fx k T'.af N).val.commutes c).trans ((fx k T'.af ⊤).val.commutes c).symm), AlgHom.commutes]
  have c2 : ∀ y y' : fx k T'.af N, ∃ V : Subgroup G, N ≤ V ∧ IsOpen (V : Set G) ∧ ∃ z z' : fx k T'.af V,
      y.1 = z.1 ∧ y'.1 = z'.1 := fun y y' =>
    ⟨towerStabilizer T' y ⊓ towerStabilizer T' y', le_inf (s1 y) (s1 y'), (s3 _).inter (s3 _), ⟨y, s2 _ _ inf_le_left⟩,
      ⟨y', s2 _ _ inf_le_right⟩, rfl, rfl⟩
  have h1 : f 1 = 1 := by have := hc 1; rwa [map_one, map_one] at this
  have h0 : f 0 = 0 := by have := hc 0; rwa [map_zero, map_zero] at this
  refine ⟨⟨⟨⟨⟨f, h1⟩, fun y y' => ?_⟩, h0, fun y y' => ?_⟩, hc⟩, fun d y y' hy => ?_⟩
  · obtain ⟨V, h1, h2, z, z', a, b⟩ := c2 y y'
    show f (y * y') = f y * f y'
    rw [hf V h1 h2 z y a, hf V h1 h2 z' y' b, hf V h1 h2 (z * z') (y * y') (by rw [MulMemClass.coe_mul, MulMemClass.coe_mul, a, b]), map_mul]
  · obtain ⟨V, h1, h2, z, z', a, b⟩ := c2 y y'
    show f (y + y') = f y + f y'
    rw [hf V h1 h2 z y a, hf V h1 h2 z' y' b, hf V h1 h2 (z + z') (y + y') (by rw [AddMemClass.coe_add, AddMemClass.coe_add, a, b]), map_add]
  · obtain ⟨V, h1, h2, z, -, a, -⟩ := c2 y y
    show f y' = T.af d (f y)
    rw [hf V h1 h2 z y a, hd V h1 h2 d z y' (by rw [hy, a])]
theorem exists_equivariant_of_isMetabelianTower (p : ℕ) [Fact p.Prime] (ml : IdentityMapOnLevels p G) (tw : TowerTransportOfStructure p G) {T T' : BranchedGaloisCover (Qb p) G} {N : Subgroup G} (hm : IsMetabelianTower p T' N)
    (st : T.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p)) : ∃ θ, IsEquivariantOnFixedField (Qb p) G T T' N θ := by
  have o : ∀ (S : BranchedGaloisCover (Qb p) G) d, S.LiesOverWithActionFixing (1 : padicAbsGaloisGroup p) (S.af d) (MulAut.conj d) ∅ := fun S d => by
    have : ((1 : padicAbsGaloisGroup p) : Qb p → Qb p) = id := funext fun c => AlgEquiv.one_apply c
    rw [this]; exact tower_lift_conj S d
  refine exists_equivariant_of_compatible_level_maps (fun V h1 h2 => (ml T T' N V hm st h1 h2).exists.choose) fun V V' h1 h2 h1' h2' d hd z z' hz => ?_
  obtain ⟨f', a, b⟩ := tw T T' V V' 1 _ _ _ _ (o T d) (o T' d) h2 hd (ml T T' N V hm st h1 h2).exists.choose_spec
  rw [(ml T T' N V' hm st h1' h2').unique (ml T T' N V' hm st h1' h2').exists.choose_spec a]
  exact b z z' hz
theorem ex_of : compactGroupEighthProperty → aTW → closedFieldGroupFirstProperty → closedFieldGroupSecondProperty → twoClosedFieldsFirstProperty → towerGroupProPFinitelyGenerated → closedFieldGroupThirdProperty := by
  intro ml tw eu rd mx mf p _ k _ _ _ G _ _ _ _ _ _ K _ _ _ sp T T' N hm st hN cl le
  obtain ⟨k0, _, _, _, ι, ι', T0, T0', U, U', ⟨J, e⟩, ⟨J', e'⟩, ⟨I, f⟩, ⟨I', f'⟩, hU⟩ :=
    rd p k G K sp (mf p k G T' N hm).2.2.1 T T' st
  have m0 := (mx p k0 k G ι T0' T' J' N (emb p k K sp).1 e').2 hm
  have m1 := (mx p k0 (Qb p) G ι' T0' U' I' N ⟨RingHom.id _⟩ f').1 m0
  obtain ⟨θ, hθ⟩ := exists_equivariant_of_isMetabelianTower p (ml p G) (tw p G) m1 hU
  obtain ⟨θ0, h0⟩ := exists_descent_of_unique_on_base f f' hθ fun θ' h' =>
    eu p (Qb p) G ⟨RingHom.id _⟩ U U' N θ θ' ((mf p _ G U' N m1).2.2.2 ⊤ le_top) hN cl le hθ h'
  obtain ⟨θ1, h1, -⟩ := exists_equivariant_extension_along_constants e e' hN h0
  exact ⟨θ1, h1⟩
end ProPGrothendieck.MetabelianQuotients
