import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.PlacesAndPoints.CentredValuation
noncomputable section
open Classical Polynomial TensorProduct
namespace PadicSections.G.PurityGeneralLinear.BaseChange₂
open HE FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
variable {ka k K : Type} [Field ka] [Finite ka] [Field k] [Algebra ka k] [FiniteDimensional ka k] [Field K] [Algebra ka K]
theorem cst (hK : B.IsFunField ka K) {x : k ⊗[ka] K} (hx : IsIntegral k x) : x ∈ (algebraMap k _).range := by
  have : Algebra.FormallyEtale ka k := .of_isSeparable _ _
  have : Algebra.FinitePresentation ka k := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Smooth ka k := ⟨inferInstance, inferInstance⟩
  obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := ka) (S := k) (B := K)).2 ⟨x, hx⟩
  obtain rfl : (toIntegralClosure ka k K y).1 = x := congrArg Subtype.val hy
  clear hy hx
  induction y with
  | zero => simp
  | add a b x y => rw [map_add]; exact add_mem x y
  | tmul a b =>
    obtain ⟨c, hc⟩ := hK.2.2 b.1 (IsIntegral.isAlgebraic b.2)
    refine ⟨c • a, ?_⟩
    show _ = a ⊗ₜ b.1
    rw [← hc, Algebra.algebraMap_eq_smul_one c, tmul_smul, smul_tmul']; rfl
theorem fld (hK : B.IsFunField ka K) : IsField (k ⊗[ka] K) := by
  have : Algebra.FormallyUnramified ka k := .of_isSeparable _ _
  have : IsReduced (K ⊗[ka] k) := Algebra.FormallyUnramified.isReduced_of_field K _
  have : IsArtinianRing (K ⊗[ka] k) := IsArtinianRing.of_finite K _
  have := IsArtinianRing.isSemisimpleRing_of_isReduced (K ⊗[ka] k)
  have := (Algebra.TensorProduct.comm ka K k).toRingEquiv.isSemisimpleRing
  refine ⟨exists_pair_ne _, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨e, he, h⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {a})
  obtain ⟨c, rfl⟩ := cst hK (x := e) ⟨X ^ 2 - X, by monicity!, by simp [sq, he.eq]⟩
  have : c ≠ 0 := by rintro rfl; simp [ha] at h
  rw [Ideal.span_singleton_eq_top.2 (this.isUnit.map _), Ideal.span_singleton_eq_top] at h
  exact h.exists_right_inv
section
variable {A D F : Type} [CommRing A] [IsDomain A] [Algebra ka A] [Algebra A K] [IsScalarTower ka A K] [IsFractionRing A K]
  [CommRing D] [IsDomain D] [Algebra k D] [Algebra A D] [Field F] [Algebra D F] [IsFractionRing D F] [Algebra k F] [Algebra ka F] [Algebra A F] [Algebra K F]
  [IsScalarTower k D F] [IsScalarTower ka k F] [IsScalarTower A D F] [IsScalarTower A K F] [IsScalarTower ka K F] [IsScalarTower ka A F]
theorem gen (hK : B.IsFunField ka K) [IsIntegrallyClosed A] [Algebra.IsIntegral A D] [Algebra.FiniteType k D]
    (hg : ∀ S : Subring F, (∀ c, algebraMap k F c ∈ S) → (∀ c, algebraMap A F c ∈ S) → ∀ x, algebraMap D F x ∈ S) : IsIntegrallyClosed D ∧ B.IsFunField k F := by
  let b := Field.powerBasisOfFiniteOfSeparable ka k
  have i : IsIntegral ka (algebraMap k F b.gen) := (Algebra.IsIntegral.isIntegral _).algebraMap
  have top : ∀ S : Subfield F, (∀ c, algebraMap k F c ∈ S) → (∀ c, algebraMap K F c ∈ S) → ∀ x, x ∈ S := fun S h1 h2 x => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    have := hg S.toSubring h1 fun c => by rw [IsScalarTower.algebraMap_apply A K F]; exact h2 _
    exact div_mem (this u) (this v)
  have sp : Algebra.IsSeparable K F := ⟨fun x => top (separableClosure K F).toSubfield (fun c => IsSeparable.tower_top K
    ((Algebra.IsSeparable.isSeparable ka c).map (IsScalarTower.toAlgHom ka k F) (algebraMap k F).injective)) (fun c => isSeparable_algebraMap c) x⟩
  have ad : Algebra.adjoin K {algebraMap k F b.gen} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic i.tower_top.isAlgebraic, eq_top_iff]
    refine fun x _ => top (IntermediateField.adjoin K {algebraMap k F b.gen}).toSubfield (fun c => ?_) (fun c => IntermediateField.algebraMap_mem _ c) x
    obtain ⟨f, rfl⟩ := b.exists_eq_aeval' c
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap K]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
  let pb := PowerBasis.ofAdjoinEqTop i.tower_top ad
  have pg : pb.gen = algebraMap k F b.gen := by simp [pb]
  have := pb.finite
  refine ⟨(isIntegrallyClosed_iff F).2 fun {y} hy => ?_, IntermediateField.fg_top_iff.2 ?_, ?_, fun y hy => ?_⟩
  · have h1 := Algebra.discr_mul_isIntegral_mem_adjoin K (R := A) (B := pb) (pg ▸ i.tower_top) (isIntegral_trans y hy)
    obtain ⟨c, hc⟩ := hK.2.2 _ (Algebra.discr_isIntegral K (R := ka) (b := pb.basis) fun j => by rw [pb.coe_basis, pg]; exact i.pow _).isAlgebraic
    have c0 : c ≠ 0 := by rintro rfl; exact Algebra.discr_not_zero_of_basis K pb.basis (by rw [← hc, map_zero])
    obtain ⟨z, hz⟩ := Algebra.adjoin_le (S := (IsScalarTower.toAlgHom A D F).range)
      (Set.singleton_subset_iff.2 ⟨algebraMap k D b.gen, by rw [pg]; exact (IsScalarTower.algebraMap_apply k D F _).symm⟩) h1
    refine ⟨algebraMap k D (algebraMap ka k c⁻¹) * z, ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, show algebraMap D F z = _ from hz, ← hc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul]
  · have := Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors D)
    exact Algebra.EssFiniteType.comp k D F
  · obtain ⟨x, hx, -⟩ := hK.2.1
    have hx' : Transcendental k (algebraMap K F x) := ((transcendental_algebraMap_iff (algebraMap K F).injective).2 hx).extendScalars k
    have h1 := trdeg_add_eq ka K (A := F)
    have h2 := trdeg_add_eq ka k (A := F)
    rw [trdeg_eq_zero (A := F), add_zero, DerivationTranscendenceDegreeOne.trdeg_one hK] at h1
    rw [trdeg_eq_zero (A := k), zero_add, ← h1] at h2
    have := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => algebraMap K F x)).2 hx').isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h2])
    exact ⟨_, hx', by have := this.isAlgebraic_field; rwa [Set.range_const] at this⟩
  · let φ : k ⊗[ka] K →ₐ[k] F := Algebra.TensorProduct.lift (Algebra.ofId k F) (IsScalarTower.toAlgHom ka K F) fun _ _ => .all _ _
    let := (fld (k := k) hK).toField
    obtain ⟨x, rfl⟩ := top φ.toRingHom.fieldRange (fun c => ⟨c ⊗ₜ 1, by simp [φ, Algebra.ofId_apply]⟩) (fun c => ⟨1 ⊗ₜ c, by simp [φ]⟩) y
    obtain ⟨c, rfl⟩ := cst hK ((isIntegral_algHom_iff φ φ.toRingHom.injective).1 hy.isIntegral)
    exact ⟨c, (φ.commutes c).symm⟩
end
variable (k) in
theorem bc {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] (h : Nice ka A 1) (hK : B.IsFunField ka (FractionRing A)) :
    ∃ _ : IsDomain (k ⊗[ka] A), Nice k (k ⊗[ka] A) 1 ∧ B.IsFunField k (FractionRing (k ⊗[ka] A)) := by
  have := (fld (k := k) hK).isDomain
  have d : IsDomain (k ⊗[ka] A) := Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom ka A (FractionRing A)))
    (Module.Flat.lTensor_preserves_injective_linearMap (M := k) (IsScalarTower.toAlgHom ka A (FractionRing A)).toLinearMap (IsFractionRing.injective A _))
  have := h.2.1
  have := h.2.2
  have : IsIntegrallyClosed A := .of_equiv (IsLocalization.atOne A (Localization.Away (1 : A))).symm.toRingEquiv
  let : Algebra A (k ⊗[ka] A) := Algebra.TensorProduct.rightAlgebra
  have : FaithfulSMul A (k ⊗[ka] A) := (faithfulSMul_iff_algebraMap_injective _ _).2 (Algebra.TensorProduct.includeRight_injective (algebraMap ka k).injective)
  let := FractionRing.liftAlgebra A (FractionRing (k ⊗[ka] A))
  have : Algebra.IsIntegral A (k ⊗[ka] A) := (Algebra.TensorProduct.commRight ka A k).isIntegral_iff.1 inferInstance
  have : IsScalarTower ka (FractionRing A) (FractionRing (k ⊗[ka] A)) := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ka A (FractionRing A), ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  obtain ⟨h1, h2⟩ := gen (k := k) (A := A) (D := k ⊗[ka] A) (F := FractionRing (k ⊗[ka] A)) hK fun S a b x => by
    induction x with
    | zero => simp
    | add a b x y => rw [map_add]; exact add_mem x y
    | tmul u v =>
      rw [show u ⊗ₜ[ka] v = algebraMap k _ u * algebraMap A _ v by simp [Algebra.TensorProduct.right_algebraMap_apply], map_mul,
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact mul_mem (a u) (b v)
  exact ⟨d, ⟨one_ne_zero, inferInstance, .of_equiv (IsLocalization.atOne (k ⊗[ka] A) (Localization.Away (1 : k ⊗[ka] A))).toRingEquiv⟩, h2⟩
end PadicSections.G.PurityGeneralLinear.BaseChange₂
