import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Polynomial
open scoped TensorProduct

theorem cx_of_linearIndependent {k k' K U : Type} [Field k] [Field k'] [Field K] [Field U] [Algebra k k'] [Algebra k K] [Algebra k' U]
    [Algebra k U] [IsScalarTower k k' U] (J : K →ₐ[k] U) (hg : adjoin k' (Set.range J) = ⊤)
    (h : ∀ (I : Type) (f : I → K), LinearIndependent k f → LinearIndependent k' fun i => J (f i)) :
    Cx (algebraMap k k') (J : K →+* U) := by
  refine Cx_of_injective_tensorProductMul J hg ?_
  let B := Module.Basis.ofVectorSpace k K
  let B' := Algebra.TensorProduct.basis k' B
  have h1 := h _ B B.linearIndependent
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h2 : (tensorProductMul k' J).toLinearMap ∘ B' = fun i => J (B i) := by
    funext i
    simp [B', Algebra.TensorProduct.basis_apply, tensorProductMul_tmul]
  have h3 := Finsupp.apply_linearCombination k' (tensorProductMul k' J).toLinearMap B' (B'.repr w)
  rw [B'.linearCombination_repr, h2] at h3
  have h4 := linearIndependent_iff.1 h1 _ (h3.symm.trans hw)
  exact B'.repr.map_eq_zero_iff.1 h4

theorem linearIndependent_of_cx {k k' K U : Type} [Field k] [Field k'] [Field K] [Field U] [Algebra k K] [Algebra k' U] {ι : k →+* k'}
    {J : K →+* U} (hC : Cx ι J) {I : Type} (f : I → K) (hf : LinearIndependent k f) :
    LinearIndependent k' fun i => J (f i) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have h1 := hC.ld _ _ (hf.comp (fun i => (s.equivFin.symm i).1) (Subtype.val_injective.comp s.equivFin.symm.injective))
  have h2 := h1.comp s.equivFin s.equivFin.injective
  convert h2 using 1
  funext i
  simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem linearIndependent_adjoin_of_pow_mul₂ {k U I : Type} [Field k] [Field U] [Algebra k U] (y : U) (f : I → U)
    (h : LinearIndependent k fun p : ℕ × I => y ^ p.1 * f p.2) : LinearIndependent k⟮y⟯ f := by
  classical
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {y}) k⟮y⟯, linearIndependent_iff']
  intro s c hc i hi
  have hq : ∀ i, ∃ q : k[X], aeval y q = (c i).1 := fun i =>
    (Algebra.adjoin_singleton_eq_range_aeval k y).le (c i).2
  choose q hq using hq
  let D := s.sup (fun i => (q i).natDegree) + 1
  have hD : ∀ i ∈ s, (q i).natDegree < D := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (q i).natDegree) hi)
  have h1 := linearIndependent_iff'.1 h (Finset.range D ×ˢ s) (fun p => (q p.2).coeff p.1) (by
    rw [Finset.sum_product_right, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    change _ = (c j).1 * f j
    rw [← hq, aeval_eq_sum_range' (hD j hj), Finset.sum_mul]
    simp only [smul_mul_assoc])
  have h2 : q i = 0 := leadingCoeff_eq_zero.1 (h1 (_, i) (Finset.mem_product.2 ⟨Finset.mem_range.2 (hD i hi), hi⟩))
  exact Subtype.ext (by rw [← hq, h2, map_zero]; rfl)

variable {k k' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
theorem exists_gn_of_gn_constant_extension {K U : Type} [Field K] [Field U] [Algebra k K] [Algebra k' U] {ι : k →+* k'}
    {J : K →+* U} (hC : Cx ι J) {n : ℕ} (h : IsFunctionFieldOfGenus k' U n) : ∃ m, IsFunctionFieldOfGenus k K m := by
  obtain ⟨x, hx⟩ : ∃ x, J x ∉ (⊥ : IntermediateField k' U) := by
    by_contra hb
    push Not at hb
    obtain ⟨y, hy⟩ := exists_nonconstant_of_genus h
    have h1 : adjoin k' (Set.range J) ≤ ⊥ := by
      rw [adjoin_le_iff]
      rintro _ ⟨z, rfl⟩
      exact hb z
    obtain ⟨c, hc⟩ := mem_bot.1 (h1 (hC.gen ▸ mem_top (x := y)))
    exact hy c hc
  have ht : Transcendental k' (J x) := fun ha => hx <| mem_bot.2 <| minpoly.mem_range_of_degree_eq_one k' _
      (IsAlgClosed.degree_eq_one_of_irreducible k' (minpoly.irreducible ha.isIntegral))
  have ht' : Transcendental k x := fun ha => hx <| by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k _
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))
    exact mem_bot.2 ⟨_, (hC.cst c).symm⟩
  have hf : FiniteDimensional k'⟮J x⟯ U := by
    obtain ⟨i, j, l, -⟩ := h
    exact (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k' U _ ht).1
  have hf' : FiniteDimensional k⟮x⟯ K := by
    let B := Module.Basis.ofVectorSpace k⟮x⟯ K
    have h0 : LinearIndependent k (fun i : ℕ => (AdjoinSimple.gen k x) ^ i) := by
      refine LinearIndependent.of_comp k⟮x⟯.val.toLinearMap ?_
      have := (Polynomial.basisMonomials k).linearIndependent.map' (aeval (R := k) x).toLinearMap
        (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.1 ht'))
      convert! this using 1
      funext i
      simp [aeval_monomial]
    have h1 := linearIndependent_of_cx hC _ (linearIndependent_smul h0 B.linearIndependent)
    have h2 := linearIndependent_adjoin_of_pow_mul₂ (k := k') (J x) (fun i => J (B i)) (by
      convert h1 using 2 with p
      rw [← map_pow, ← map_mul]; rfl)
    have := h2.finite
    exact Module.Finite.of_basis B
  let φ := RatFunc.algEquivOfTranscendental x ht'
  let i' : Algebra (RatFunc k) K := ((algebraMap k⟮x⟯ K).comp φ.toRingEquiv.toRingHom).toAlgebra
  have l' : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap k⟮x⟯ K (φ _)
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
  have j : FiniteDimensional (RatFunc k) K :=
    Module.Finite.of_equiv_equiv φ.symm.toRingEquiv (RingEquiv.refl K) (RingHom.ext fun u => by
      change algebraMap k⟮x⟯ K (φ (φ.symm u)) = algebraMap _ K u
      rw [φ.apply_symm_apply])
  exact ⟨_, i', j, l', rfl⟩

theorem limitTowerFunctionFieldDescent_holds : limitTowerFunctionFieldDescent := by
  intro p _ k _ _ _ K _ _ _ Q _ _ _ _ _ _ g a b _ x T hF hex hg
  let _ : Algebra k K := x.toAlgebra
  let _ : Algebra k T.KK := ((algebraMap K T.KK).comp x).toAlgebra
  have : IsScalarTower k K T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K0 : IntermediateField k T.KK :=
    { carrier := FixedByLiftedAutomorphisms x T
      mul_mem' := fun hy hz σ τ h1 h2 => by rw [map_mul, hy σ τ h1 h2, hz σ τ h1 h2]
      add_mem' := fun hy hz σ τ h1 h2 => by rw [map_add, hy σ τ h1 h2, hz σ τ h1 h2]
      algebraMap_mem' := fun c σ τ h1 h2 => (h2.1 (x c)).trans (congrArg _ (h1 c))
      inv_mem' := fun y hy σ τ h1 h2 => by rw [map_inv₀, hy σ τ h1 h2] }
  have key : ∀ (σ : K ≃+* K) τ κ, (∀ c, ∃ c', σ (x c) = x c') → T.LiesOverWithActionFixing σ τ κ ∅ → ∀ z ∈ K0, τ z ∈ K0 := by
    intro σ τ κ hs h z hz σ' τ' h1 h2
    have h3 := hz ((σ.trans σ').trans σ.symm) ((τ.trans τ').trans τ.symm) (fun c => by
      obtain ⟨c', hc⟩ := hs c
      simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hc, h1]) ⟨fun c => by
        simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, h.1, h2.1, RingEquiv.apply_symm_apply], fun d w => by
        simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, h.2.1, h2.2.1, RingEquiv.apply_symm_apply,
          MulAut.one_apply], by simp⟩
    simpa only [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] using h3
  have st : ∀ d, ∀ z ∈ K0, T.af d z ∈ K0 := fun d z hz σ τ h1 h2 => by
    rw [h2.2.1, hz σ τ h1 h2]; rfl
  have st' : ∀ d z, T.af d z ∈ K0 ↔ z ∈ K0 := fun d z => ⟨fun h => by
    have := st d⁻¹ _ h
    rwa [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply] at this, st d z⟩
  let af : Q →* RingAut K0 :=
    { toFun := fun d => dn_res K0 (T.af d) (st' d)
      map_one' := RingEquiv.ext fun z => Subtype.ext (by show T.af 1 z.1 = z.1; rw [map_one]; rfl)
      map_mul' := fun d e => RingEquiv.ext fun z => Subtype.ext (by
        show T.af (d * e) z.1 = T.af d (T.af e z.1); rw [map_mul]; rfl) }
  have hg' : adjoin K (Set.range K0.val) = ⊤ := by
    rw [← hg]
    congr 1
    exact Subtype.range_coe
  have hC : Cx x (K0.val : K0 →+* T.KK) := cx_of_linearIndependent K0.val hg' fun I f hf =>
    linearIndependent_of_semilinear_extensions_artin _ (hf.map' K0.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)) fun σ hσ => by
      obtain ⟨τ, hτ⟩ := hex σ hσ
      exact ⟨τ.toRingHom, hτ.1, fun i => (f i).2 σ τ hσ hτ⟩
  have he : ∀ d z, (K0.val : K0 →+* T.KK) (af d z) = T.af d ((K0.val : K0 →+* T.KK) z) := fun _ _ => rfl
  have lin : ProfiniteSurfaceGroupLocal.Lin k af := ⟨fun d c => Subtype.ext (T.lin.1 d (x c)), fun z => by
    convert T.lin.2 z.1 using 3
    exact Subtype.ext_iff⟩
  have inj : Function.Injective af := by
    rw [injective_iff_map_eq_one]
    intro d hd
    refine T.inj ?_
    rw [map_one]
    have h1 : adjoin K (Set.range (K0.val : K0 →+* T.KK)) ≤ fx K T.af (Subgroup.zpowers d) := by
      refine adjoin.mono _ _ _ ?_
      rintro _ ⟨z, rfl⟩ e ⟨m, rfl⟩
      simp only
      rw [← he, map_zpow, hd, one_zpow]; rfl
    ext w
    exact ((ga_holds₂ K Q T).1 _ w).1 (h1 (by rw [hC.gen]; trivial)) d (Subgroup.mem_zpowers d)
  have curveCondition : ∃ m, IsFunctionFieldOfGenus k (fx k af ⊤) m := by
    obtain ⟨J', c', -⟩ := (constantExtension_subfield k K x _ _ _ hC (fx k af ⊤)).2
    have h4 := (constantExtensionFixedField_holds k K Q x _ _ _ hC af T.af lin T.lin.1 he).2 ⊤
    exact exists_gn_of_gn_constant_extension c' (h4 ▸ hF.1)
  have hRs : AllPlacesRational k K0 := by
    obtain ⟨m, h⟩ := curveCondition
    obtain ⟨y, -, -, hy⟩ := (finiteOrbitsTranscendenceOne_holds k Q K0 af lin).2.2 m h
    exact rational_residue_of_isAlgebraic k K0 y hy
  let T1 : BranchedGaloisCover k Q :=
    { KK := K0, af := af, lin := lin, inj := inj, curveCondition := curveCondition
      ram := ⟨∅, fun O d hd h => by
        obtain ⟨O', h'⟩ := dn_free (constantExtension_existsUnique_place k K) hC hRs af T.af T.lin he O d h
        exact absurd (hF.2 O' d h') hd⟩ }
  have hE1 : T1.Ext x T (K0.val : K0 →+* T.KK) := ⟨hC.cst, he, hC.gen⟩
  refine ⟨T1, ((glu_holds₂ k K Q x T1 T1 T T _ _ hE1 hE1).2.2.2.2 g).2 hF, fun s σ τ κ hs h => ?_⟩
  have hτ : ∀ z, τ z ∈ K0 ↔ z ∈ K0 := fun z => ⟨fun hz => by
    have := key σ.symm τ.symm κ.symm (fun c => ⟨s.symm c, by rw [RingEquiv.symm_apply_eq, hs, s.apply_symm_apply]⟩)
      ⟨fun c => by rw [RingEquiv.symm_apply_eq, h.1, σ.apply_symm_apply], fun d w => by
        rw [RingEquiv.symm_apply_eq, h.2.1, κ.apply_symm_apply, τ.apply_symm_apply], by simp⟩ _ hz
    rwa [τ.symm_apply_apply] at this, key σ τ κ (fun c => ⟨_, hs c⟩) h z⟩
  exact ⟨dn_res K0 τ hτ, fun c => Subtype.ext ((h.1 (x c)).trans (congrArg _ (hs c))),
    fun d z => Subtype.ext (h.2.1 d z.1), by simp⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
