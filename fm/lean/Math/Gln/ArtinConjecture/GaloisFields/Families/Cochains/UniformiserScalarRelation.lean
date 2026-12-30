import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LocalOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UOperatorUniformizer
open ArtinGalois.Fam CategoryTheory
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

theorem cochain_smul {R G : Type} [CommRing R] [Group G] {V : Rep R G} (ψ ψ' : V ⟶ V) (s : R)
    (h : ∀ f, ψ'.hom.toLinearMap f = s • ψ.hom.toLinearMap f) :
    (groupCohomology.cochainsFunctor R G).map ψ' = s • (groupCohomology.cochainsFunctor R G).map ψ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun g => ?_)
  exact h (x g)

theorem main (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (op : OpHyp D c W0 n 𝔞 cc)
    {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) {π π' : w.adicCompletion D.K}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ)
    (h' : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π' (normalizedActionOnCoefficients D c W0 n 𝔞 w π') ψ') :
    ∃ s : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ, cochainMapOfHom D ψ' = (s : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D ψ := by
  have hπ := h.1
  have hπ' := h'.1
  have hp := ArtinGaloisProofs.LevelGaloisStability.p_mem hw
  let S : Fin D.N → Prop := fun j => j ≠ lastIndex₂ D
  have hd : ∀ j, ArtinGaloisProofs.GaloisPOperator.dd w S π j ≠ 0 := fun j => by
    unfold ArtinGaloisProofs.GaloisPOperator.dd; split_ifs <;> simp [ArtinGaloisProofs.GaloisPOperator.unif_ne0 hπ]
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag w _ hd
  let ε : Fin D.N → w.adicCompletion D.K := fun j => ArtinGaloisProofs.GaloisPOperator.dd w S π' j / ArtinGaloisProofs.GaloisPOperator.dd w S π j
  have hε : ∀ j, Valued.v (ε j) = 1 := fun j => by
    simp only [ε, ArtinGaloisProofs.GaloisPOperator.dd]
    split_ifs <;> simp [map_div₀, map_inv₀, show Valued.v π' = _ from hπ', show Valued.v π = _ from hπ,
      WithZero.exp_ne_zero]
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  obtain ⟨u0, hu0⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag w ε fun j e => by simpa [e] using hε j
  have hu : u0 ∈ LevelSubgroup D n cc := ArtinGaloisProofs.GaloisPOperator.u0_mem hw hε hu0
  have ht2 : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.GaloisPOperator.dd w S π')) (u0 * t) := by
    have := ArtinGaloisProofs.GaloisPOperator.loc_mul hu0 ht
    rwa [show (fun j => ε j * ArtinGaloisProofs.GaloisPOperator.dd w S π j) = ArtinGaloisProofs.GaloisPOperator.dd w S π' from
      funext fun j => div_mul_cancel₀ _ (hd j)] at this
  rw [ArtinGaloisProofs.GaloisPOperator.diagonal_dd_ne_lastN] at ht ht2
  obtain ⟨r, hr⟩ := ArtinGaloisProofs.GaloisPOperator.lowestWeightEigenvalue_cmp c (w := ⟨w, hp⟩) (w' := ⟨w, hp⟩) (RingEquiv.refl _) hπ hπ'
  let ν : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ := inverseNebentypus D c n 𝔞 u0⁻¹
  refine ⟨ν * Units.map (algebraMap c.O (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)).toMonoidHom r, ?_⟩
  obtain ⟨-, hopn, hcomp⟩ := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
  refine cochain_smul ψ ψ' _ fun f => ?_
  refine ArtinGaloisProofs.GaloisPOperator.fn_eq_smul_of_dct_conj (MulEquiv.refl (FiniteAdelicGL₁₁ D)) LinearMap.id (fun _ => Iff.rfl)
    (fun v u e x => by
      have hvu : v = u := Subtype.ext e
      subst hvu
      rfl) LinearMap.id (fun _ _ => rfl) hu
    (repsEx_holds B D (LevelSubgroup D n cc) hopn hcomp t) (h.2 t ht) (h'.2 _ ht2) (fun x => ?_) f
  have m1 : ∀ y ∈ DescendedBasicLattice c W0, ((lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D t)) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => normalisedDiagonalPreservesLattice_holds D c W0 ⟨w, hp⟩ π (pPart D t) hw hπ
      ⟨fun v hv => ht.2 v.1 fun h => hv (Subtype.ext h), ht.1⟩ y hy
  have m2 : ∀ y ∈ DescendedBasicLattice c W0, ((lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π')⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D (u0 * t))) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => normalisedDiagonalPreservesLattice_holds D c W0 ⟨w, hp⟩ π' (pPart D (u0 * t)) hw hπ'
      ⟨fun v hv => ht2.2 v.1 fun h => hv (Subtype.ext h), ht2.1⟩ y hy
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n 𝔞 cc op.2.2]
  unfold normalizedActionOnCoefficients
  rw [dif_pos hp, dif_pos hp, ArtinGaloisProofs.GaloisPOperator.epsilon_isZ_eq_pPart hp π ht, ArtinGaloisProofs.GaloisPOperator.epsilon_isZ_eq_pPart hp π' ht2]
  unfold scAct
  rw [dif_pos m1, dif_pos m2, Units.val_mul, Units.coe_map]
  simp only [LinearMap.smul_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, LinearMap.id_coe, id_eq]
  rw [← LinearMap.comp_apply (LinearMap.baseChange _ _), ← LinearMap.baseChange_comp]
  rw [mul_smul, algebraMap_smul, ← LinearMap.smul_apply (r : c.O), ← LinearMap.baseChange_smul]
  refine congrArg (ν • ·) (LinearMap.congr_fun (congrArg (LinearMap.baseChange _) (LinearMap.ext fun y => Subtype.ext ?_)) x)
  show WeylModulePadicRepresentation (WFb W0) (pPart D u0⁻¹) (((lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π')⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D (u0 * t))) y.1) =
    ((r : c.O) : Ql B.p) • (((lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D t)) y.1)
  have hmul : pPart D u0⁻¹ * pPart D (u0 * t) = pPart D t :=
    funext fun v => by show atW D v.1 u0⁻¹ * atW D v.1 _ = atW D v.1 _; rw [← map_mul, inv_mul_cancel_left]
  simp only [LinearMap.smul_apply, map_smul]
  rw [hr, mul_smul, ← hmul, map_mul]
  rfl

end ArtinGaloisProofs.UOperatorUniformizer

theorem ArtinGalois.Fam.uOperatorUniformizerChange_holds : ArtinGalois.Fam.UOperatorUniformizerChange := by
  unfold ArtinGalois.Fam.UOperatorUniformizerChange
  intro B D c W0 n 𝔞 cc op w hw π π' ψ ψ' h h'
  exact ArtinGaloisProofs.UOperatorUniformizer.main c W0 n 𝔞 cc op hw h h'
