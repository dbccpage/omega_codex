import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.FinitePart
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison ArtinGaloisProofs.DeRhamAugmentation₂

theorem ArtinGalois.HarmonicFormComparison.deRhamAugmentation_holds : ArtinGalois.HarmonicFormComparison.DeRhamAugmentation := by
  unfold ArtinGalois.HarmonicFormComparison.DeRhamAugmentation
  intro B D j wt V _ _ σ ρi hW hE U Uw S _
  have : FiniteDimensional ℂ V := by
    obtain ⟨l, e, -, -⟩ := hW
    exact e.symm.finiteDimensional
  let augL : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U →ₗ[ℂ] Om D j ρi U 0 :=
    { toFun := fun f => ⟨augmentationZeroForm D j ρi f.1, aug_mem D j hE U f.1 f.2⟩
      map_add' := fun f g => Subtype.ext (AlternatingMap.ext fun X => funext fun x => by
        simp [augmentationZeroForm_apply, augmentationFunction])
      map_smul' := fun c f => Subtype.ext (AlternatingMap.ext fun X => funext fun x => by
        simp [augmentationZeroForm_apply, augmentationFunction]) }
  let φ : (DiagonalInvariantFunctionsRep D U σ).IntertwiningMap (DifferentialFormsRep D j ρi U 0) :=
    ⟨augL, fun γ => LinearMap.ext fun f =>
      Subtype.ext (AlternatingMap.ext fun X => funext fun x => aug_equiv D j hE γ f.1 x)⟩
  have hval : ∀ f X x, (((Rep.ofHom φ).hom f : Om D j ρi U 0) : Alt D V 0) X x = augmentationFunction D j ρi f.1 x :=
    fun f X x => rfl
  have htw1 : ∀ g : FiniteAdelicGL₁₁ D, (fun ι => twistedInfiniteCoordinate D j ι (p1 D g)) = 1 := fun g => funext fun ι => twistedCoord_finiteInclusion D j ι g
  refine ⟨Rep.ofHom φ, fun f X x => rfl, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    funext g
    have := congrArg (fun w : Om D j ρi U 0 => (w : Alt D V 0) (fun i => i.elim0) (p1 D g)) hf
    simp only at this
    rw [hval] at this
    unfold augmentationFunction at this
    rw [htw1, finitePart_finiteInclusion, inv_one, map_one, Module.End.one_apply] at this
    simpa using this
  · intro d hd v
    constructor
    · intro h0
      have hfv : (fun g : FiniteAdelicGL₁₁ D => ClosedZeroFormFunction D j v (p1 D g)) ∈ LevelInvariantFunctions₂ D (R := ℂ) (M := V) U := by
        intro u hu g
        show ClosedZeroFormFunction D j v (p1 D (g * u)) = ClosedZeroFormFunction D j v (p1 D g)
        rw [p1_mul]
        unfold ClosedZeroFormFunction
        have e : (fun ι => twistedInfiniteCoordinate D j ι (p1 D g * p1 D u)) = fun ι => twistedInfiniteCoordinate D j ι (p1 D g) := by
          funext ι; rw [twistedCoord_mul, twistedCoord_finiteInclusion D j ι u, mul_one]
        rw [e]
        congr 1
        unfold v0
        exact v.2.2.2.1 _ u hu _ _ (p1_part D u)
      refine ⟨⟨_, hfv⟩, ?_⟩
      apply Subtype.ext
      refine AlternatingMap.ext fun X => funext fun x => ?_
      rw [hval, v0_eq]
      show ρi (fun ι => twistedInfiniteCoordinate D j ι x)⁻¹ (ClosedZeroFormFunction D j v (p1 D (adelicFinitePart D x))) = v0 D j v x
      have hx : x = p1 D (adelicFinitePart D x) * ((p1 D (adelicFinitePart D x))⁻¹ * x) := by group
      have hF : ClosedZeroFormFunction D j v x = ClosedZeroFormFunction D j v (p1 D (adelicFinitePart D x)) := by
        conv_lhs => rw [hx]
        exact Fw_mul_eq_of_finP_eq_one D j hE d hd v h0 _ (by rw [map_mul, map_inv, finitePart_finiteInclusion, inv_mul_cancel]) _
      rw [← hF]
      unfold ClosedZeroFormFunction
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    · rintro ⟨f, rfl⟩
      apply Subtype.ext
      refine AlternatingMap.ext fun X => funext fun x => ?_
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).1
      intro ℓ
      rw [hd 0 _ X x ℓ]
      simp only [diagonalChevalleyEilenbergValue, chevalleyEilenbergPairTerm, map_zero, add_zero, Fin.sum_univ_succ, Finset.univ_eq_empty,
        Finset.sum_empty, Fin.val_zero, pow_zero, one_mul]
      exact augmentationFunction_closed D j hE f.1 (X 0) x ℓ
