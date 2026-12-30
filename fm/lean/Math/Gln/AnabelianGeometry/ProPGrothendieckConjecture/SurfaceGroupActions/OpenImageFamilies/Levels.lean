import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem towerLevelFields_holds : ProPGrothendieck.SurfaceActionWeightCriterion.TowerLevelFields := by
  intro p _ Y k _ _ _ T hT x hx ht N
  let A := fx k T.af ⊤
  let B := fx k T.af N.toSubgroup
  let x0 : A := ⟨x, hx⟩
  have ht0 : Transcendental k x0 := fun ha => ht (ha.algHom A.val)
  have hf : FiniteDimensional k⟮x0⟯ A := by
    obtain ⟨_, _, _, -⟩ := hT.1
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
  have hR : relfinrank k⟮x⟯ A = Module.finrank k⟮x0⟯ A := by
    rw [← relfinrank_top_right, ← relfinrank_map_map _ _ A.val, adjoin_map, Set.image_singleton,
      ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  let _ : Algebra A B := (inclusion (tower_fixedField_top_le T N.toSubgroup)).toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional A B := (tower_finrank_level_eq_index T _ N.isOpen).1
  have hd : Module.finrank A B = N.toSubgroup.index := (tower_finrank_level_eq_index T _ N.isOpen).2
  let iB : Algebra (RatFunc k) B := ((algebraMap A B).comp (algebraMap (RatFunc k) A)).toAlgebra
  have : IsScalarTower (RatFunc k) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have jB : FiniteDimensional (RatFunc k) B := Module.Finite.trans A B
  have lB : IsScalarTower k (RatFunc k) B := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) A B, ← IsScalarTower.algebraMap_apply k (RatFunc k) A,
      ← IsScalarTower.algebraMap_apply]
  let M : CoordinatisedFunctionField k := { F := B }
  have hMx : M.x = algebraMap A B x0 := by rw [← hX]; rfl
  have hMc : ∀ c, M.x - M.κ c = algebraMap A B (x0 - algebraMap k A c) := fun c => by rw [hMx]; rfl
  have ho : ∀ P : Place k B, ∃ V : Place k A, ∀ f, FunctionFieldAdelesRiemannRoch.ord P (algebraMap A B f) = FunctionFieldAdelesRiemannRoch.ord V f := fun P => by
    obtain ⟨V, hV⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k A B).1 P
    obtain ⟨t, hu⟩ := exists_isUnif_thm V
    refine ⟨V, fun f => ?_⟩
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul hV hu, show FunctionFieldAdelesRiemannRoch.ord P (algebraMap A B t) = 1 from (level_ord_eq_one_and_isUnif T hT _ N.isOpen P V t hV hu).1, one_mul]
  refine ⟨M, B.val, fieldRange_val B, by rw [hMx]; rfl, ?_, ?_, fun P => ?_, fun S hS P hP => ?_⟩
  · have h1 := (FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ k A B (fun _ => 1) fun P V t hV hu => (level_ord_eq_one_and_isUnif T hT _ N.isOpen P V t hV hu).1.symm).2
    have h2 : FunctionFieldAdelesRiemannRoch.gen k A = Y.g := genus_unique₂ hT.1 ⟨iA, jA, lA, rfl⟩
    have h3 : 2 ≤ Y.g := Y.sf.1
    rw [h2, hd] at h1
    simp only [sub_self, finsum_zero, add_zero] at h1
    change FunctionFieldAdelesRiemannRoch.gen k B = _
    obtain ⟨g, hg⟩ : ∃ g, Y.g = g + 1 := ⟨Y.g - 1, by omega⟩
    rw [hg] at h1 ⊢
    rw [Nat.add_sub_cancel]
    push_cast at h1
    zify
    linarith
  · change Module.finrank (RatFunc k) B = _ * relfinrank k⟮x⟯ A
    rw [hR, ← hA, ← hd, mul_comm, Module.finrank_mul_finrank]
  · change _ ≤ ((relfinrank k⟮x⟯ A : ℕ) : ℤ)
    obtain ⟨V, hV⟩ := ho P
    rw [hR]
    unfold CoordinatisedFunctionField.e
    split_ifs
    · rw [hMc]
      exact (hV _).trans_le (ord_sub_algebraMap_le_finrank_adjoin ht0 V _)
    · rw [hMx]
      exact (congrArg Neg.neg (hV _)).trans_le (neg_ord_le_finrank_adjoin ht0 V)
  · obtain ⟨O, hO⟩ := (level_places_extend_and_restrict T _ N.isOpen).1 P
    have h1 := NodalCurveReduction.valuation_sub_ev_lt_one P hP.1
    have h2 : B.val (M.x - M.κ (CoordinatisedFunctionField.ev P M.x)) = x - algebraMap k T.KK (CoordinatisedFunctionField.ev P M.x) := by rw [hMc]; rfl
    have h3 := hS.2 O _ hP.2 (h2 ▸ (valuation_map_lt_one_iff_of_comap_eq₂ _ hO _).2 h1)
    unfold CoordinatisedFunctionField.e
    rw [if_pos hP.1]
    refine FunctionFieldAdelesRiemannRoch.ord_unif P ⟨NodalCurveReduction.x_sub_const_ne_zero _, h1, fun z hz => (valuation_map_le_iff_of_comap_eq _ hO _ _).1 ?_⟩
    exact (h3 _ ((valuation_map_lt_one_iff_of_comap_eq₂ _ hO _).2 hz)).trans_eq (congrArg _ h2.symm)

end ProPGrothendieck.SurfaceActionWeightCriterion
