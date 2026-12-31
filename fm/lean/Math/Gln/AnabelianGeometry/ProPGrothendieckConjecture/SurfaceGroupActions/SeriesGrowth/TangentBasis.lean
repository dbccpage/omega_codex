import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
theorem exists_derivation_of_isTranscendenceBasis {k C ι : Type} [Field k] [CharZero k] [Field C] [Algebra k C] {x : ι → C} (hx : IsTranscendenceBasis k x) (w : ι → C) :
    ∃ δ : Derivation k C C, ∀ i, δ (x i) = w i := by
  letI : Algebra (MvPolynomial ι k) C := (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] C).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) C := IsScalarTower.of_algebraMap_eq fun a => ((MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] C).commutes a).symm
  haveI : FaithfulSMul (MvPolynomial ι k) C := (faithfulSMul_iff_algebraMap_injective _ _).2 hx.1
  haveI : Algebra.IsAlgebraic (MvPolynomial ι k) C := by
    have := hx.isAlgebraic
    refine ⟨fun c => ?_⟩
    refine (isAlgebraic_ringHom_iff_of_comp_eq hx.1.aevalEquiv (RingHom.id C) Function.injective_id ?_).1 (this.isAlgebraic c)
    ext a
    · simp [RingHom.algebraMap_toAlgebra]
    · simp [RingHom.algebraMap_toAlgebra]
  letI := FractionRing.liftAlgebra (MvPolynomial ι k) C
  haveI := FractionRing.isScalarTower_liftAlgebra (MvPolynomial ι k) C
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι k)) C := Algebra.IsAlgebraic.extendScalars (R := MvPolynomial ι k) (IsFractionRing.injective _ _)
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing (MvPolynomial ι k)) (nonZeroDivisors (MvPolynomial ι k))
  haveI := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial ι k)) C
  haveI := Algebra.FormallyEtale.comp (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) C
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial ι k) C
  let D0 : Derivation k (MvPolynomial ι k) C := MvPolynomial.mkDerivation k w
  refine ⟨(hb.lift D0.liftKaehlerDifferential).compDer (KaehlerDifferential.D k C), fun i => ?_⟩
  have h1 : x i = algebraMap (MvPolynomial ι k) C (MvPolynomial.X i) := by simp [RingHom.algebraMap_toAlgebra]
  have h2 := hb.lift_eq D0.liftKaehlerDifferential (KaehlerDifferential.D k _ (MvPolynomial.X i))
  rw [KaehlerDifferential.map_D, ← h1] at h2
  refine Eq.trans h2 ?_
  simp [D0]

theorem exists_derivation_of_algebraicIndependent {k C ι : Type} [Field k] [CharZero k] [Field C] [Algebra k C] {x : ι → C} (hx : AlgebraicIndependent k x) (w : ι → C) :
    ∃ δ : Derivation k C C, ∀ i, δ (x i) = w i := by
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := k) hx.to_subtype_range
  obtain ⟨δ, hδ⟩ := exists_derivation_of_isTranscendenceBasis hb fun c => Function.extend x w 0 c
  refine ⟨δ, fun i => ?_⟩
  have := hδ ⟨x i, ht ⟨i, rfl⟩⟩
  rwa [hx.injective.extend_apply] at this

theorem derivationWithPrescribedValues_holds : TDX := by
  intro k C _ _ _ _ m s z u hz hu a w
  have h0 : AlgebraicIndependent k fun _ : Unit => z 0 := algebraicIndependent_unique_type_iff.2 hz
  have h1 := h0.sumElim_of_tower (S := IntermediateField.adjoin k (Set.range z)) (by
    rintro _ ⟨_, rfl⟩
    exact ⟨⟨z 0, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩, rfl⟩) hu
  obtain ⟨δ, hδ⟩ := exists_derivation_of_algebraicIndependent h1 (Sum.elim w fun _ => a)
  exact ⟨δ, hδ (.inr ()), fun l => hδ (.inl l)⟩
end ProPGrothendieck.SeriesGrowthTranscendence
