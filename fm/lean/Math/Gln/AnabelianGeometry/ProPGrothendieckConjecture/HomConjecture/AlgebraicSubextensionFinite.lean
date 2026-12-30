import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Defs

noncomputable section
namespace ProPGrothendieck
open IntermediateField Cardinal TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem finite_of_isAlgebraic_of_essFiniteType (F E L : Type) [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [Algebra.IsAlgebraic F E] [Algebra.EssFiniteType F L] : Module.Finite F E := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F L
  have hE : AlgebraicIndependent E ((↑) : s → L) := hs.1.extendScalars E
  let : Algebra (MvPolynomial s F) L := (MvPolynomial.aeval (R := F) ((↑) : s → L)).toRingHom.toAlgebra
  let : Algebra (MvPolynomial s E) L := (MvPolynomial.aeval (R := E) ((↑) : s → L)).toRingHom.toAlgebra
  have : IsScalarTower F (MvPolynomial s F) L := IsScalarTower.of_algebraMap_eq fun x =>
    ((MvPolynomial.aeval (R := F) ((↑) : s → L)).commutes x).symm
  have : IsScalarTower (MvPolynomial s F) (MvPolynomial s E) L := IsScalarTower.of_algebraMap_eq fun x =>
    (MvPolynomial.aeval_map_algebraMap E ((↑) : s → L) x).symm
  have : FaithfulSMul (MvPolynomial s F) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hs.1
  have : Algebra.IsAlgebraic (MvPolynomial s F) L := by
    have := hs.isAlgebraic
    refine ⟨fun x => ?_⟩
    refine IsAlgebraic.of_ringHom_of_comp_eq (hs.1.aevalEquiv : MvPolynomial s F →+* _) (RingHom.id L)
      (this.isAlgebraic x) hs.1.aevalEquiv.surjective Function.injective_id ?_
    exact RingHom.ext fun y => rfl
  let : Algebra (FractionRing (MvPolynomial s F)) L := FractionRing.liftAlgebra _ _
  have : IsScalarTower F (FractionRing (MvPolynomial s F)) L := .to₁₃₄ F (MvPolynomial s F) _ L
  have : Algebra.EssFiniteType (FractionRing (MvPolynomial s F)) L := .of_comp F _ L
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial s F)) L :=
    Algebra.IsAlgebraic.extendScalars (R := MvPolynomial s F) (IsFractionRing.injective _ _)
  have hf : Module.Finite (FractionRing (MvPolynomial s F)) L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  rw [← Module.rank_lt_aleph0_iff] at hf ⊢
  rw [IsFractionRing.rank_right_eq (MvPolynomial s F)] at hf
  have h1 := rank_mvPolynomial_mvPolynomial F E s
  rw [lift_id] at h1
  rw [← h1]
  exact (LinearMap.rank_le_of_injective (IsScalarTower.toAlgHom (MvPolynomial s F) (MvPolynomial s E) L).toLinearMap hE).trans_lt hf

theorem finitelyGeneratedFieldIsCurve_holds : FinitelyGeneratedFieldIsCurve := by
  intro K L _ _ _ _ n hfg htr
  have : Algebra.EssFiniteType K L := fg_top_iff.1 hfg
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have hc := hs.cardinalMk_eq_trdeg
  obtain ⟨t, hts, ht⟩ := (Cardinal.le_mk_iff_exists_subset (c := (n : Cardinal)) (s := s)).1
    (by rw [hc, htr]; exact_mod_cast Nat.le_succ n)
  have hti : AlgebraicIndependent K ((↑) : t → L) := hs.1.mono hts
  have htf : t.Finite := Set.finite_coe_iff.1 (Cardinal.mk_lt_aleph0_iff.1 (ht ▸ Cardinal.natCast_lt_aleph0))
  set K0 := adjoin K (Set.range ((↑) : t → L)) with hK0
  have h0 : Algebra.trdeg K K0 = n := by
    rw [← hti.aevalEquivField.trdeg_eq, ← trdeg_add_eq K (MvPolynomial t K),
      trdeg_eq_zero_iff.2 (IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial t K))), add_zero,
      MvPolynomial.trdeg_of_isDomain, lift_id, ht]
  have : Algebra.EssFiniteType K K0 := essFiniteType_iff.2 (fg_adjoin_of_finite (by simpa using htf))
  have : Algebra.EssFiniteType K0 L := .of_comp K _ L
  have := finite_of_isAlgebraic_of_essFiniteType K0 (algebraicClosure K0 L) L
  have : FaithfulSMul K0 (algebraicClosure K0 L) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : IsScalarTower K (algebraicClosure K0 L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : Algebra.trdeg K (algebraicClosure K0 L) = n := by
    rw [← trdeg_add_eq K K0, h0, trdeg_eq_zero, add_zero]
  have h2 : Algebra.trdeg (algebraicClosure K0 L) L = 1 := by
    have := trdeg_add_eq K (algebraicClosure K0 L) (A := L)
    rw [h1, htr, Nat.cast_succ, add_comm, add_comm (n : Cardinal)] at this
    exact (Cardinal.add_nat_inj n).1 this
  have h3 : Algebra.EssFiniteType K (algebraicClosure K0 L) := .comp K K0 _
  exact ⟨(algebraicClosure K0 L).restrictScalars K, essFiniteType_iff.1 h3, h1, h2,
    algebraicClosure.algebraicClosure_eq_bot K0 L⟩

theorem vs_holds₂ : SubPadicOfFinitelyGenerated := by
  rintro p _ K K1 _ _ _ hfg ⟨F, _, _, hF, ⟨i⟩⟩
  let : Algebra K F := i.toAlgebra
  have : Algebra.EssFiniteType K K1 := fg_top_iff.1 hfg
  have : Algebra.EssFiniteType ℚ_[p] F := fg_top_iff.1 hF
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (F ⊗[K] K1)
  let := Ideal.Quotient.field m
  have h : Algebra.EssFiniteType ℚ_[p] ((F ⊗[K] K1) ⧸ m) := .comp _ F _
  exact ⟨(F ⊗[K] K1) ⧸ m, inferInstance, inferInstance, fg_top_iff.2 h,
    ⟨(Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight (R := K) (A := F) (B := K1)).toRingHom⟩⟩

end ProPGrothendieck
