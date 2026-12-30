import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.MovingPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PermutationIntertwines
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.ResidueDegreeOne
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.NormalizedDiagonalPreservesLattice
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisPOperator
open ArtinGalois.Fam CategoryTheory
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

theorem loc_diag (w : RamanujanSelberg.Pl D.K) (f : Fin D.N → w.adicCompletion D.K) (hf : ∀ j, f j ≠ 0) :
    ∃ t, IsLocAt D w (Matrix.diagonal f) t :=
  locEx_holds B D w ⟨Matrix.diagonal f, Matrix.diagonal fun j => (f j)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
       exact congrArg _ (funext fun j => mul_inv_cancel₀ (hf j)),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
       exact congrArg _ (funext fun j => inv_mul_cancel₀ (hf j))⟩

theorem loc_mul {w : RamanujanSelberg.Pl D.K} {f g : Fin D.N → w.adicCompletion D.K} {s t : FiniteAdelicGL₁₁ D}
    (hs : IsLocAt D w (Matrix.diagonal f) s) (ht : IsLocAt D w (Matrix.diagonal g) t) :
    IsLocAt D w (Matrix.diagonal fun j => f j * g j) (s * t) :=
  ⟨by rw [map_mul, Units.val_mul, hs.1, ht.1, Matrix.diagonal_mul_diagonal],
    fun v hv => by rw [map_mul, hs.2 v hv, ht.2 v hv, one_mul]⟩

theorem unif_ne0 {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (h : IsUnif π) : π ≠ 0 := fun e => by
  rw [IsUnif, e, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

theorem diagonal_dd_ne_lastN (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    Matrix.diagonal (dd w (fun j => j ≠ lastIndex₂ D) π) =
      Matrix.diagonal (fun j => if j = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) := by
  congr 1
  funext j
  unfold dd
  by_cases hj : j = lastIndex₂ D <;> simp [hj]

theorem epsilon_isZ_eq_pPart {w : RamanujanSelberg.Pl D.K} (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) (π : w.adicCompletion D.K) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal fun j => if j = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) t) :
    Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t := by
  have hz : IsUniformiserDiagonalElement ⟨w, hp⟩ π (pPart D t) :=
    ⟨fun v hv => ht.2 v.1 fun h => hv (Subtype.ext h), ht.1⟩
  have he := Classical.epsilon_spec (⟨_, hz⟩ : ∃ g, IsUniformiserDiagonalElement ⟨w, hp⟩ π g)
  funext v
  by_cases hv : v = ⟨w, hp⟩
  · subst hv
    exact Units.ext (he.2.trans hz.2.symm)
  · rw [he.1 v hv, hz.1 v hv]

structure Ctx (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (γ : AbsGaloisRat) (hγ : GalK D γ)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) : Prop where
  op : OpHyp D c W0 n 𝔞 cc
  ad : AdExt D γ hγ a
  perm : IsPermV D W0 γ hγ P
  stab : ∀ u, gA D a γ u ∈ LevelSubgroup D n cc ↔ u ∈ LevelSubgroup D n cc
  neb : ∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n 𝔞 (gA D a γ v) = inverseNebentypus D c n 𝔞 v
  hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0

variable {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ} {γ : AbsGaloisRat} {hγ : GalK D γ} {hγ' : GalK D γ⁻¹}
  {a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K} {P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)}
  (X : Ctx c W0 n 𝔞 cc γ hγ a P)
  {φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
  (hφ : ∀ f g, (φ.hom.toLinearMap f).1 (gA D a γ g) =
    LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict X.hP) (f.1 g))
  {w w' : RamanujanSelberg.Pl D.K} {ψw : w.adicCompletion D.K ≃+* w'.adicCompletion D.K} (hm : Move a γ hγ w w' ψw)
include hm hφ

theorem rn_op (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (k : ℕ)
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w k (positiveMonoidAction D c W0 n 𝔞) ψ)
    (h' : IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w' k (positiveMonoidAction D c W0 n 𝔞) ψ') :
    galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D ψ ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ := by
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hw
  obtain ⟨e, he⟩ := (eUnif_holds B D i n w hi).1
  obtain ⟨t, ht⟩ := loc_diag w (fun j' : Fin D.N => if j'.val < k then (if Str D w then e (D.unif i n) else (e (D.unif i n))⁻¹) else 1)
    (fun j => by split_ifs <;> simp [ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne e])
  have hg : ArtinGaloisProofs.AuxiliaryPlaceOperator.Good D w k t := ⟨n, i, hi, e, he, ht⟩
  have hg' := rn_good hm hw hg
  have hw' : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w' := (ArtinGaloisProofs.LevelGaloisStability.In_iff hm.rel _).2 hw
  have hdc : IsDoubleCosetOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t (positiveMonoidAction D c W0 n 𝔞) ψ := h n i hi e he t (by convert ht using 4)
  have hdc' : IsDoubleCosetOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) (gA D a γ t) (positiveMonoidAction D c W0 n 𝔞) ψ' := by
    obtain ⟨n1, j1, hj1, e1, he1, hl1⟩ := hg'
    exact h' n1 j1 hj1 e1 he1 _ (by convert hl1 using 4)
  obtain ⟨-, hopn, hcomp⟩ := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
  obtain ⟨Rs, hRs, -⟩ := repsEx_holds B D (LevelSubgroup D n cc) hopn hcomp t
  have key := cochain_comm (gK D γ⁻¹ hγ') φ ψ ψ' (1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) fun f => by
    rw [one_smul]
    refine fn_comm_of_doubleCoset_conj (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ) _ X.stab φ.hom.toLinearMap hφ ⟨Rs, hRs⟩ hdc hdc' (fun u hu u' hu' x => ?_) f
    show positiveMonoidAction D c W0 n 𝔞 (gA D a γ (u * t * u')) _ = _
    rw [map_mul, map_mul]
    have c1 := ArtinGaloisProofs.AuxiliaryPlaceOperator.cmp eUnif_holds resOne_holds X.op hw k hg ⟨u, hu⟩ ⟨u', hu'⟩
    have c2 := ArtinGaloisProofs.AuxiliaryPlaceOperator.cmp eUnif_holds resOne_holds X.op hw' k hg' ⟨_, (X.stab u).2 hu⟩ ⟨_, (X.stab u').2 hu'⟩
    rw [c1, c2]
    exact (ArtinGaloisProofs.GaloisOperatorOnForms.baseChange_comm_coefficientModuleRep X.hP X.op.2.2 X.neb (fun v _ y _ => galVRep_holds B D W0 γ hγ a P v X.ad X.perm y)
      _ _ (by simp only [Subgroup.coe_mul, map_mul]) x).symm
  rw [one_smul] at key
  exact key

theorem p_op (hw : D.LiesAbovePlaceSet₂ D.P w) {π : w.adicCompletion D.K} {π' : w'.adicCompletion D.K} (hπ : IsUnif π) (hπ' : IsUnif π')
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ)
    (h' : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w' π' (normalizedActionOnCoefficients D c W0 n 𝔞 w' π') ψ') :
    ∃ s : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ, galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D ψ' =
      (s : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • (cochainMapOfHom D ψ ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ) := by
  have hw' : D.LiesAbovePlaceSet₂ D.P w' := (ArtinGaloisProofs.LevelGaloisStability.In_iff hm.rel _).2 hw
  have hp := ArtinGaloisProofs.LevelGaloisStability.p_mem hw
  have hp' := ArtinGaloisProofs.LevelGaloisStability.p_mem hw'
  let S : Fin D.N → Prop := fun j => j ≠ lastIndex₂ D
  have hπφ := unif_map ψw hπ
  have hd : ∀ j, dd w S π j ≠ 0 := fun j => by unfold dd; split_ifs <;> simp [unif_ne0 hπ]
  have hd1 : ∀ j, dd w' S (ψw π) j ≠ 0 := fun j => by unfold dd; split_ifs <;> simp [unif_ne0 hπφ]
  obtain ⟨t, ht⟩ := loc_diag w _ hd
  have ht1 : IsLocAt D w' (Matrix.diagonal (dd w' S (ψw π))) (gA D a γ t) :=
    isLocAt_gA_diagonal hm (n := n) (Or.inl hw) S (unif_ne0 hπ) ht
  let ε : Fin D.N → w'.adicCompletion D.K := fun j => dd w' S π' j / dd w' S (ψw π) j
  have hε : ∀ j, Valued.v (ε j) = 1 := fun j => by
    simp only [ε, dd]
    split_ifs <;> simp [map_div₀, map_inv₀, show Valued.v π' = _ from hπ', show Valued.v (ψw π) = _ from hπφ,
      WithZero.exp_ne_zero]
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  obtain ⟨u0, hu0⟩ := loc_diag w' ε fun j e => by simpa [e] using hε j
  have hu : u0 ∈ LevelSubgroup D n cc := u0_mem hw' hε hu0
  have ht2 : IsLocAt D w' (Matrix.diagonal (dd w' S π')) (u0 * gA D a γ t) := by
    have := loc_mul hu0 ht1
    rwa [show (fun j => ε j * dd w' S (ψw π) j) = dd w' S π' from funext fun j => div_mul_cancel₀ _ (hd1 j)] at this
  rw [diagonal_dd_ne_lastN] at ht ht1 ht2
  obtain ⟨r, hr⟩ := lowestWeightEigenvalue_cmp c (w := ⟨w, hp⟩) (w' := ⟨w', hp'⟩) ψw hπ hπ'
  let ν : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ := inverseNebentypus D c n 𝔞 u0⁻¹
  refine ⟨ν * Units.map (algebraMap c.O (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)).toMonoidHom r, ?_⟩
  obtain ⟨-, hopn, hcomp⟩ := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
  refine cochain_comm (gK D γ⁻¹ hγ') φ ψ ψ' _ fun f => ?_
  have hV : ∀ v x, P (WeylModulePadicRepresentation (WFb W0) (pPart D v) x) = WeylModulePadicRepresentation (WFb W0) (pPart D (gA D a γ v)) (P x) :=
    fun v x => galVRep_holds B D W0 γ hγ a P v X.ad X.perm x
  refine fn_eq_smul_of_dct_conj (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ) _ X.stab
    (ArtinGaloisProofs.GaloisOperatorOnForms.baseChange_comm_coefficientModuleRep X.hP X.op.2.2 X.neb fun v _ x _ => hV v x) φ.hom.toLinearMap hφ hu
    (repsEx_holds B D (LevelSubgroup D n cc) hopn hcomp t) (h.2 t ht) (h'.2 _ ht2) (fun x => ?_) f
  have m1 : ∀ y ∈ DescendedBasicLattice c W0, ((lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D t)) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => normalisedDiagonalPreservesLattice_holds D c W0 ⟨w, hp⟩ π (pPart D t) hw hπ
      ⟨fun v hv => ht.2 v.1 fun h => hv (Subtype.ext h), ht.1⟩ y hy
  have m2 : ∀ y ∈ DescendedBasicLattice c W0, ((lowestWeightEigenvalue (basic D) ⟨w', hp'⟩ π')⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D (u0 * gA D a γ t))) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => normalisedDiagonalPreservesLattice_holds D c W0 ⟨w', hp'⟩ π' (pPart D (u0 * gA D a γ t)) hw' hπ'
      ⟨fun v hv => ht2.2 v.1 fun h => hv (Subtype.ext h), ht2.1⟩ y hy
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n 𝔞 cc X.op.2.2]
  unfold normalizedActionOnCoefficients
  rw [dif_pos hp, dif_pos hp', epsilon_isZ_eq_pPart hp π ht, epsilon_isZ_eq_pPart hp' π' ht2]
  unfold scAct
  rw [dif_pos m1, dif_pos m2, Units.val_mul, Units.coe_map]
  simp only [LinearMap.smul_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [← LinearMap.comp_apply (LinearMap.baseChange _ _), ← LinearMap.baseChange_comp,
    ← LinearMap.comp_apply (LinearMap.baseChange _ _), ← LinearMap.baseChange_comp,
    ← LinearMap.comp_apply (LinearMap.baseChange _ _) (LinearMap.baseChange _ _), ← LinearMap.baseChange_comp]
  rw [mul_smul, algebraMap_smul, ← LinearMap.smul_apply (r : c.O), ← LinearMap.baseChange_smul]
  refine congrArg (ν • ·) (LinearMap.congr_fun (congrArg (LinearMap.baseChange _) (LinearMap.ext fun y => Subtype.ext ?_)) x)
  show WeylModulePadicRepresentation (WFb W0) (pPart D u0⁻¹) (((lowestWeightEigenvalue (basic D) ⟨w', hp'⟩ π')⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D (u0 * gA D a γ t))) (P y.1)) =
    ((r : c.O) : Ql B.p) • P (((lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D t)) y.1)
  have hmul : pPart D u0⁻¹ * pPart D (u0 * gA D a γ t) = pPart D (gA D a γ t) :=
    funext fun v => by show atW D v.1 u0⁻¹ * atW D v.1 _ = atW D v.1 _; rw [← map_mul, inv_mul_cancel_left]
  simp only [LinearMap.smul_apply, map_smul]
  rw [hV, hr, mul_smul, ← hmul, map_mul]
  rfl

end ArtinGaloisProofs.GaloisPOperator
