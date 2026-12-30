import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.InertiaInner

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField Fa)
open scoped Pointwise Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q)
theorem isUnif_inclusion_of_no_inertia (N : Subgroup Q) (hN : IsOpen (N : Set Q)) (V' : Place k (fx k T.af N)) (V : Place k (fx k T.af ⊤))
    (hT : ∀ O : Place k T.KK, O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = V.1 → ∀ d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1) (t : fx k T.af ⊤)
    (h : V'.1.comap (inclusion (tower_fixedField_top_le T N) : _ →+* fx k T.af N) = V.1) (ht : IsUnif V t) : IsUnif V' (inclusion (tower_fixedField_top_le T N) t) := by
  let _ : Algebra (fx k T.af ⊤) (fx k T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af ⊤) (fx k T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx k T.af ⊤) (fx k T.af N) := (tower_finrank_level_eq_index T N hN).1
  have hd : Module.finrank (fx k T.af ⊤) (fx k T.af N) = N.index := (tower_finrank_level_eq_index T N hN).2
  obtain ⟨g, hg⟩ := T.curveCondition
  obtain ⟨m, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx k T.af N) hg
  obtain ⟨_, _, _, -⟩ := hg
  obtain ⟨h1, h2, h3⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k (fx k T.af ⊤) (fx k T.af N)).2 V t ht
  have hc := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.index_le_ncard_places_over ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (fx k T.af ⊤).val (fx k T.af N).val (inclusion (tower_fixedField_top_le T N)) T.lin (base_level_is_fixed_field T) N ⊥ hN
    (level_is_fixed_field_of_subgroup T N) (fun _ => rfl) inferInstance bot_le V hT h1
  rw [finsum_mem_eq_finite_toFinset_sum _ h1] at h3
  exact FunctionFieldAdelesRiemannRoch.isUnif_of_ord V' <| ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.eq_one_of_sum_eq_of_le_card h1.toFinset _ _ (fun a ha => h2 a (h1.mem_toFinset.1 ha)) h3
    (by rw [hd, ← Set.ncard_eq_toFinset_card _ h1]; exact hc) V' (h1.mem_toFinset.2 h)
theorem exists_functionField_fixed_by_openSubgroup {x0 : fx k T.af ⊤} (ht : Transcendental k x0.1) (N : OpenSubgroup Q) :
    ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK), (∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w) ∧ i M.x = x0.1 := by
  have ht0 : Transcendental k x0 := fun ha => ht (IntermediateField.isAlgebraic_iff.1 ha)
  let A := fx k T.af ⊤
  let B := fx k T.af N.toSubgroup
  have hf : FiniteDimensional k⟮x0⟯ A := by
    obtain ⟨_, _, _, _, -⟩ := T.curveCondition
    exact (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k A _ ht0).1
  let φ := RatFunc.algEquivOfTranscendental x0 ht0
  let iA : Algebra (RatFunc k) A := ((algebraMap k⟮x0⟯ A).comp φ.toRingEquiv.toRingHom).toAlgebra
  have lA : IsScalarTower k (RatFunc k) A := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap k⟮x0⟯ A (φ _)
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
  have hA : Module.finrank (RatFunc k) A = Module.finrank k⟮x0⟯ A :=
    Algebra.finrank_eq_of_equiv_equiv φ.toRingEquiv (RingEquiv.refl A) (RingHom.ext fun _ => rfl)
  have jA : FiniteDimensional (RatFunc k) A := Module.finite_of_finrank_pos (hA ▸ Module.finrank_pos)
  have hX : algebraMap (RatFunc k) A RatFunc.X = x0 := by
    change ((φ RatFunc.X : k⟮x0⟯) : A) = x0
    rw [RatFunc.algEquivOfTranscendental_apply]
    simp
  let _ : Algebra A B := (inclusion (tower_fixedField_top_le T N.toSubgroup)).toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional A B := (tower_finrank_level_eq_index T _ N.isOpen).1
  let iB : Algebra (RatFunc k) B := ((algebraMap A B).comp (algebraMap (RatFunc k) A)).toAlgebra
  have : IsScalarTower (RatFunc k) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have jB : FiniteDimensional (RatFunc k) B := Module.Finite.trans A B
  have lB : IsScalarTower k (RatFunc k) B := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) A B, ← IsScalarTower.algebraMap_apply k (RatFunc k) A,
      ← IsScalarTower.algebraMap_apply]
  let M : CoordinatisedFunctionField k := { F := B }
  have hMx : M.x = algebraMap A B x0 := by rw [← hX]; rfl
  exact ⟨M, B.val, fun w => ⟨fun ⟨f, e⟩ => e ▸ (tower_mem_fixedField_iff T _ _).1 f.2, fun h => ⟨⟨w, (tower_mem_fixedField_iff T _ w).2 h⟩, rfl⟩⟩, by rw [hMx]; rfl⟩
theorem gaussPointInertiaCentralises_holds : GaussPointInertiaCentralises := by
  intro k Q _ _ _ _ _ _ _ _ _ T x
  refine ⟨fun B hx hT => ⟨fun ha => hx.1 (IntermediateField.isAlgebraic_iff.2 ha), fun O a ha h z hz => ?_⟩, fun k₀ _ _ _ O π hπ => ⟨fun ht => ?_, fun R σ τ κ F hR ov al hF hi => ?_⟩⟩
  · obtain ⟨V, hV⟩ := (level_places_extend_and_restrict T ⊤ isOpen_univ).2 O
    have h1 := (valuation_map_lt_one_iff_of_comap_eq₂ _ hV (x - algebraMap k _ a)).1 h
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
    obtain ⟨V', hV'⟩ := (level_places_extend_and_restrict T _ N.isOpen).2 O
    exact valuation_le_uniformizer_of_lt_one (tower_fixedField_top_le T _) hV' (isUnif_inclusion_of_no_inertia T _ N.isOpen V' V (fun P e d => hT P d a ha ((valuation_map_lt_one_iff_of_comap_eq₂ _ e (x - algebraMap k _ a)).2 h1)) (x - algebraMap k _ a) (place_comap_inclusion_eq _ hV hV')
      ⟨fun e => hx.1 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a), h1, hx.2 V a ha h1⟩) ((tower_mem_fixedField_iff T _ z).2 hN) hz
  · obtain ⟨M, i, -, e⟩ := exists_functionField_fixed_by_openSubgroup T ht ⊤
    obtain ⟨Φ⟩ := NodalCurveReduction.gaussFamilyFirstStatement_holds k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
    obtain ⟨v, -⟩ := (NodalCurveReduction.gaussValueGroupApproximation_holds k k₀ O π hπ M Unit _ _ Φ fun _ => one_ne_zero).1 ()
    obtain ⟨R, h⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (i : M.F →+* T.KK) (Φ.R v)
    exact ⟨R, e ▸ (gs_map_iff h i.commutes O M.x).2 ((ga_zero_one_iff_gs O M _).1 (Φ.ga v))⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k _).injective
  have ga := tower_mem_fixedField_iff T ⊤
  have := isGalois_fixedField_top F T.KK
  set E := fixedField (⊤ : Subgroup (T.KK ≃ₐ[F] T.KK))
  have fe (s : RingAut T.KK) (h : ∀ z ∈ F, s z = z) (z : E) : s z = z := (mem_fixedField_iff _ _).1 z.2 (AlgEquiv.ofRingEquiv (f := s) fun a => h a a.2) trivial
  obtain ⟨t, t1, t2⟩ := exists_inertia_lift R ((fx k T.af ⊤).toSubfield.toIntermediateField (K := E) fun z => (ga _).2 fun d _ => fe _ (fun a m => (ga a).1 (hF a m).1 d trivial) z)
    (AlgEquiv.ofRingEquiv (f := τ) (fe τ fun a m => (hF a m).2)) hi
  obtain ⟨q, -, hq⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (τ⁻¹ * (t : RingAut T.KK)) fun z h => by
    have : t z = τ z := t2 z ((ga z).2 h)
    exact (congrArg τ.symm this).trans (τ.symm_apply_apply z)
  have e (z) : t z = τ (T.af q z) := by rw [hq]; exact (τ.apply_symm_apply _).symm
  refine ⟨(κ q)⁻¹, fun d hd => ?_⟩
  have : (κ (q * d * q⁻¹))⁻¹ * d = 1 := by
    rw [← inv_eq_one, mul_inv_rev, inv_inv]
    refine eq_one_of_inertia_liesOverGaussPoint T hπ x.2 (exists_functionField_fixed_by_openSubgroup T (transcendental_of_liesOverGaussPoint hR)) hR _ fun w m => ?_
    obtain ⟨z, rfl⟩ := t.surjective w
    have zm : z ∈ R := by
      by_contra n
      have a : R.valuation z⁻¹ < 1 := valuation_lt_one_iff_eq_zero_or_inv_notMem₂.2 (.inr (by rwa [inv_inv]))
      have b := R.valuation.map_add_lt (t1 _ ((R.valuation_le_one_iff _).1 a.le)) a
      rw [sub_add_cancel, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at b
      exact b.elim (fun c => n (c ▸ zero_mem _)) fun c => c m
    have c : T.af (κ (q * d * q⁻¹)) (t z) = t (T.af d z) := by
      rw [e, e, ← ov.2.1, ← RingAut.mul_apply (T.af (q * d * q⁻¹)), ← map_mul, ← RingAut.mul_apply (T.af q), ← map_mul, inv_mul_cancel_right]
    rw [← valuation_map_lt_one_iff_of_kp hd, map_sub, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left, c, ← sub_sub_sub_cancel_right _ _ (T.af d z), ← map_sub]
    exact R.valuation.map_sub_lt (t1 _ ((hd z).2 zm)) ((valuation_map_lt_one_iff_of_kp hd).2 (t1 z zm))
  rw [inv_mul_eq_one, map_mul, map_mul, map_inv] at this
  calc κ d = (κ q)⁻¹ * (κ q * κ d * (κ q)⁻¹) * (κ q)⁻¹⁻¹ := by group
    _ = _ := by rw [this]
end ProPGrothendieck.SurfaceActionWeightCriterion
