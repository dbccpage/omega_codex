import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField Fa)
open scoped Pointwise Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q)
theorem level_unramified_of_coord_mem {x : fx k T.af ⊤} (hT : ∀ (P : Place k T.KK) d, x.1 ∈ P.1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d P P → d = 1) (N : Subgroup Q) (hN : IsOpen (N : Set Q)) (V' : Place k (fx k T.af N))
    (V : Place k (fx k T.af ⊤)) (hx : x ∈ V.1) (t : fx k T.af ⊤) (h : V'.1.comap (inclusion (tower_fixedField_top_le T N) : _ →+* fx k T.af N) = V.1)
    (ht : IsUnif V t) : FunctionFieldAdelesRiemannRoch.ord V' (inclusion (tower_fixedField_top_le T N) t) = 1 := by
  obtain ⟨g, hg⟩ := T.curveCondition
  let _ : Algebra (fx k T.af ⊤) (fx k T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af ⊤) (fx k T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx k T.af ⊤) (fx k T.af N) := (tower_finrank_level_eq_index T N hN).1
  have hd : Module.finrank (fx k T.af ⊤) (fx k T.af N) = N.index := (tower_finrank_level_eq_index T N hN).2
  obtain ⟨m, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx k T.af N) hg
  obtain ⟨_, _, _, -⟩ := hg
  obtain ⟨h1, h2, h3⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k (fx k T.af ⊤) (fx k T.af N)).2 V t ht
  have hc := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.index_le_ncard_places_over ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (fx k T.af ⊤).val (fx k T.af N).val (inclusion (tower_fixedField_top_le T N)) T.lin (base_level_is_fixed_field T) N ⊥ hN
    (level_is_fixed_field_of_subgroup T N) (fun _ => rfl) inferInstance bot_le V (fun O e f hf => hT O f (e.ge hx) hf) h1
  rw [finsum_mem_eq_finite_toFinset_sum _ h1] at h3
  exact ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.eq_one_of_sum_eq_of_le_card h1.toFinset _ _ (fun a ha => h2 a (h1.mem_toFinset.1 ha)) h3
    (by rw [hd, ← Set.ncard_eq_toFinset_card _ h1]; exact hc) V' (h1.mem_toFinset.2 h)
theorem exists_fixedField_level_etale {x0 : fx k T.af ⊤} (hT : ∀ (P : Place k T.KK) d, x0.1 ∈ P.1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d P P → d = 1) {S : Finset k} (hS : IsUnramifiedOutside₄ x0 S) (N : OpenSubgroup Q) :
    ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK), (∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w) ∧ i M.x = x0.1 ∧ M.IsEtaleOutside S := by
  let A := fx k T.af ⊤
  let B := fx k T.af N.toSubgroup
  have ht0 := hS.1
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
  have hMc : ∀ c, M.x - M.κ c = algebraMap A B (x0 - algebraMap k A c) := fun c => by rw [hMx]; rfl
  refine ⟨M, B.val, fun w => ⟨fun ⟨f, e⟩ => e ▸ (tower_mem_fixedField_iff T _ _).1 f.2, fun h => ⟨⟨w, (tower_mem_fixedField_iff T _ w).2 h⟩, rfl⟩⟩, by rw [hMx]; rfl, fun P hP => ?_⟩
  obtain ⟨V, hV⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k A B).1 P
  have h1 := (valuation_map_lt_one_iff_of_comap_eq₂ _ hV _).1 (hMc _ ▸ NodalCurveReduction.valuation_sub_ev_lt_one P hP.1)
  unfold CoordinatisedFunctionField.e
  rw [if_pos hP.1, hMc]
  exact level_unramified_of_coord_mem T hT _ N.isOpen P V (hV.le (hMx ▸ hP.1 :)) _ hV ⟨fun e => ht0 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap _), h1, hS.2 V _ hP.2 h1⟩
variable [TotallyDisconnectedSpace Q] {k₀ : Type} [Field k₀] [CharZero k₀] [IsAlgClosed k₀] {O : ValuationSubring k} {π : k → k₀}
theorem eq_one_of_inertia_liesOverGaussPoint (hπ : NodalCurveReduction.IsResidueMap₂ O π) {x : T.KK} (hx : x ∈ fx k T.af ⊤) (lv : ∀ N : OpenSubgroup Q, ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK), (∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w) ∧ i M.x = x)
    {R : ValuationSubring T.KK} (hR : LiesOverGaussPoint O x R) (d : Q) (hd : ∀ z ∈ R, R.valuation (T.af d z - z) < 1) : d = 1 := by
  refine T.inj ?_
  ext z
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
  obtain ⟨M, i, hm, rfl⟩ := lv N.toOpenSubgroup
  obtain ⟨Φ⟩ := NodalCurveReduction.gaussFamilyFirstStatement_holds k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
  obtain ⟨v, ⟨-, hv⟩, -⟩ := Φ.all () (R.comap i) ((ga_zero_one_iff_gs O M _).2 ((gs_map_iff (e := (i : M.F →+* T.KK)) (fun _ => Iff.rfl) i.commutes O M.x).1 hR))
  have h1 : ∀ f, ∃ g, i g = T.af d (i f) := fun f => (hm _).2 fun c hc => by
    have := (hm _).1 ⟨f, rfl⟩ _ (N.isNormal'.conj_mem' c hc d)
    rw [← RingAut.mul_apply, ← map_mul, show c * d = d * (d⁻¹ * c * d) by group, map_mul, RingAut.mul_apply, this]
  choose g hg using h1
  have hj : Function.Injective i := i.toRingHom.injective
  have h2 : ∀ u, T.af d (i (algebraMap (RatFunc k) M.F u)) = i (algebraMap (RatFunc k) M.F u) := fun u => by
    have h3 : ∀ q : k[X], T.af d (i (algebraMap (RatFunc k) M.F (algebraMap _ _ q))) = i (algebraMap (RatFunc k) M.F (algebraMap _ _ q)) := fun q => by
      induction q using Polynomial.induction_on with
      | C a => rw [RatFunc.algebraMap_C, NodalCurveReduction.algebraMap_ratFunc_C_eq_const₂, i.commutes, T.lin.1]
      | add q q' h h' => simp only [map_add, h, h']
      | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, map_mul, h, RatFunc.algebraMap_X]; exact congrArg _ ((tower_mem_fixedField_top_iff T _).1 hx d)
    rw [← u.num_div_denom]
    simp only [map_div₀, h3]
  let γ : M.F →ₐ[RatFunc k] M.F :=
    { toFun := g, map_one' := hj (by simp [hg]), map_zero' := hj (by simp [hg]), map_mul' := fun a b => hj (by simp [hg]), map_add' := fun a b => hj (by simp [hg])
      commutes' := fun u => hj (by rw [hg, h2]) }
  have h4 := (openImage_v_zero_holds k k₀ O π hπ M Unit _ _ Φ (fun _ => one_ne_zero) v).1 (AlgEquiv.ofBijective γ (Algebra.IsAlgebraic.algHom_bijective γ)) fun f hf => by
    rw [hv] at hf ⊢
    refine (valuation_map_lt_one_iff_of_mem_iff₂ (e := (i : M.F →+* T.KK)) (V := R) (fun _ => Iff.rfl) _).1 ?_
    have := hd _ hf
    rwa [RingHom.coe_coe, ← hg, ← map_sub] at this
  obtain ⟨f, rfl⟩ := (hm z).2 hN
  rw [← hg, map_one]
  exact congrArg i (congrArg (· f) h4)
theorem goodReduction_inertia_inner_holds : GoodReductionInertiaInner := by
  intro k Q _ _ _ _ _ _ _ _ _ T k₀ _ _ _ O π x B hπ hE hT hB hI
  have lv := exists_fixedField_level_etale T hT hE
  obtain ⟨x, hx⟩ := x
  obtain ⟨R, hR⟩ : ∃ R, LiesOverGaussPoint O x R := by
    obtain ⟨M, i, -, rfl, -⟩ := lv ⊤
    obtain ⟨Φ⟩ := NodalCurveReduction.gaussFamilyFirstStatement_holds k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
    obtain ⟨v, -⟩ := (NodalCurveReduction.gaussValueGroupApproximation_holds k k₀ O π hπ M Unit _ _ Φ fun _ => one_ne_zero).1 ()
    obtain ⟨R, h⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (i : M.F →+* T.KK) (Φ.R v)
    exact ⟨R, (gs_map_iff h i.commutes O M.x).2 ((ga_zero_one_iff_gs O M _).1 (Φ.ga v))⟩
  have uq : ∀ R', LiesOverGaussPoint O x R' → R' = R := fun R' h => SetLike.ext fun z => by
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
    obtain ⟨M, i, hm, rfl, he⟩ := lv N.toOpenSubgroup
    obtain ⟨Φ⟩ := NodalCurveReduction.gaussFamilyFirstStatement_holds k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
    have := (openImage_v_one_holds k k₀ O π hπ M B Φ hB hI he).1
    have h1 : ∀ R', LiesOverGaussPoint O (i M.x) R' → ∃ v, Φ.R v = R'.comap i := fun R' h =>
      (Φ.all () (R'.comap i) ((ga_zero_one_iff_gs O M _).2 ((gs_map_iff (e := (i : M.F →+* T.KK)) (fun _ => Iff.rfl) i.commutes O M.x).1 h))).exists.imp fun _ h => h.2
    obtain ⟨f, rfl⟩ := (hm z).2 hN
    obtain ⟨v, e⟩ := h1 R hR
    obtain ⟨v', e'⟩ := h1 R' h
    exact SetLike.ext_iff.1 (e'.symm.trans (Subsingleton.elim v v' ▸ e)) f
  have kp : ∀ d z, T.af d z ∈ R ↔ z ∈ R := fun d z => SetLike.ext_iff.1 (uq (R.comap (T.af d : T.KK →+* T.KK))
    ((gs_map_iff (e := (T.af d : T.KK →+* T.KK)) (fun _ => Iff.rfl) (T.lin.1 d) O x).1 (by rwa [RingHom.coe_coe, (tower_mem_fixedField_top_iff T x).1 hx]))) z
  refine ⟨R, hR, fun σ τ κ F ov al hF hi => ?_⟩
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
  refine ⟨(κ q)⁻¹, MulEquiv.ext fun d => ?_⟩
  have hd : PreservesValuationSubring₃ (T.af d) R := kp d
  rw [MulAut.conj_apply]
  have : (κ (q * d * q⁻¹))⁻¹ * d = 1 := by
    rw [← inv_eq_one, mul_inv_rev, inv_inv]
    refine eq_one_of_inertia_liesOverGaussPoint T hπ hx (fun N => (lv N).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩) hR _ fun w m => ?_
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
