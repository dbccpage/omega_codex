import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.OpenIdeal
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.UProductFactorisation
open NumberField IsDedekindDomain Matrix ArtinGalois.Fam CategoryTheory ArtinGaloisProofs.GaloisPOperator
open scoped Classical
open DworkFamily.St (Ql AbsGaloisRat)
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinSoluble.X.Fr.LevelHomologicalAlgebra
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {γ : AbsGaloisRat} {hγ : GalK D γ} {hγ' : GalK D γ⁻¹}

theorem intertwine {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M}
    (e : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D) (Q : M → M) (φ : Fu D U ρ → Fu D U ρ) (h : ∀ f g, (φ f).1 (e g) = Q (f.1 g)) (v u : U) (E : e v = u) (x) :
    Q (ρ v x) = ρ u (Q x) := by
  obtain ⟨f, rfl⟩ : ∃ f : Fu D U ρ, f.1 1 = x := by
    refine ⟨⟨fun g => if h : g ∈ U then ρ ⟨g, h⟩⁻¹ x else 0, fun u g => ?_⟩, (dif_pos U.one_mem).trans (show ρ 1⁻¹ x = x by simp)⟩
    by_cases h : g ∈ U
    · exact (dif_pos (mul_mem h u.2)).trans (show ρ (⟨g, h⟩ * u)⁻¹ x = _ by simp [h])
    · simp [h, mul_mem_cancel_right u.2]
  have := h f (1 * (v⁻¹ : U))
  rw [f.2, e.map_mul, show e (v⁻¹ : U) = (u⁻¹ : U) by simp [E], (φ f).2, h, inv_inv, inv_inv] at this
  exact this.symm

variable {φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
  {a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K} {P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)}

theorem stab_of (ha : AdExt D γ hγ a) (h : 1 ≤ cc) (u) : gA D a γ u ∈ LevelSubgroup D n cc ↔ u ∈ LevelSubgroup D n cc :=
  (galStab_holds B D n cc γ hγ a ha (fun u hu => galStabIn_holds B D n cc γ hγ h u hu a ha.1) u).symm

variable (hγ φ a P) in
structure Acts : Prop where
  op : OpHyp D c W0 n 𝔞 cc
  ad : AdExt D γ hγ a
  perm : IsPermV D W0 γ hγ P
  stab : ∀ u, gA D a γ u ∈ LevelSubgroup D n cc ↔ u ∈ LevelSubgroup D n cc
  hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0
  eq : ∀ f g, (φ.hom.toLinearMap f).1 (gA D a γ g) = LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict hP) (f.1 g)

namespace Acts
variable (X : Acts hγ φ a P)
include X

theorem hQ (v u : LevelSubgroup D n cc) (E : gA D a γ v.1 = u.1) (x : LatticeCoefficientModule D c W0 n 𝔞) :
    LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict X.hP) (coefficientModuleRep D c W0 n 𝔞 cc v x) =
      coefficientModuleRep D c W0 n 𝔞 cc u (LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict X.hP) x) :=
  intertwine (ρ := coefficientModuleRep D c W0 n 𝔞 cc) (gA D a γ) _ φ.hom.toLinearMap X.eq v u E x

theorem p_op {w w' : RamanujanSelberg.Pl D.K} {ψw} (hm : Move a γ hγ w w' ψw)
    (hw : D.LiesAbovePlaceSet₂ D.P w) {π : w.adicCompletion D.K} {π' : w'.adicCompletion D.K} (hπ : IsUnif π) (hπ' : IsUnif π')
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
    X.hQ φ.hom.toLinearMap X.eq hu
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


end Acts

variable (op : OpHyp D c W0 n 𝔞 cc) (h : IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ)
include op h

theorem exists_acts : ∃ a P, Acts hγ φ a P := by
  obtain ⟨a, ha⟩ := (adUniqEx_holds B D γ hγ).1
  obtain ⟨P, p, q⟩ := (permUniqEx_holds B D c W0 γ hγ).1
  exact ⟨a, P, op, ha, p, stab_of ha op.2.1, q, h a P q ha.1 ha.2 p⟩

theorem gal_up (op' : OpHyp D c W0 n 𝔞 (cc + 1)) : ∃ φ', IsGalOpI D c W0 n 𝔞 (cc + 1) γ hγ hγ' φ' ∧
    ∀ f, (ArtinGaloisProofs.LevelInclusion.incl op op').hom.toLinearMap (φ.hom.toLinearMap f) = φ'.hom.toLinearMap ((ArtinGaloisProofs.LevelInclusion.incl op op').hom.toLinearMap f) := by
  obtain ⟨a, P, X⟩ := exists_acts op h
  obtain ⟨φ', e⟩ : ∃ φ', IsGalOpAP D c W0 n 𝔞 (cc + 1) γ hγ' a P X.hP φ' := by
    refine ⟨ArtinGaloisProofs.GaloisOperatorOnForms.phiHom D (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ) (gK D γ⁻¹ hγ') (LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict X.hP))
      (fun u hu => (stab_of X.ad op'.2.1 (gA D a.symm γ u)).1 (by rwa [ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply])) (fun v u e x => ?_)
      (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGalois_rationalEmbedding_galois_inv a γ hγ hγ' X.ad.1), fun f g => ?_⟩
    · rw [ArtinGaloisProofs.LevelInclusion.rho_eq op op' u, ArtinGaloisProofs.LevelInclusion.rho_eq op op' v]; exact X.hQ ⟨v.1, ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n cc v.2⟩ ⟨u.1, ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n cc u.2⟩ e x
    · exact ArtinGaloisProofs.GaloisOperatorOnForms.phiHom_apply D _ _ _ _ _ _ f g
  refine ⟨φ', fun a' P' _ h1 h2 h3 => ?_, fun f => Subtype.ext (funext fun g => ?_)⟩
  · obtain rfl := (adUniqEx_holds B D γ hγ).2 a' a ⟨h1, h2⟩ X.ad
    obtain rfl := (permUniqEx_holds B D c W0 γ hγ).2 P' P h3 X.perm
    exact e
  · obtain ⟨g, rfl⟩ : ∃ x, gA D a γ x = g := (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ).surjective g
    exact (X.eq f g).trans (e ((ArtinGaloisProofs.LevelInclusion.incl op op').hom.toLinearMap f) g).symm

theorem gal_perm {π : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} {U : _ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)}
    (hU : ∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (π w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (π w)) (U w)) :
    ∃ e : _ ↪ _, ∀ w, ∃ s : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ, galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D (U (e w)) =
      (s : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • (cochainMapOfHom D (U w) ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ) := by
  obtain ⟨a, P, X⟩ := exists_acts op h
  choose t hm using move_ex (hγ := hγ) X.ad
  refine ⟨⟨fun w => ⟨t w.1, (ArtinGaloisProofs.LevelGaloisStability.In_iff (hm w.1).choose_spec.rel _).2 w.2⟩, fun x y e => ?_⟩,
    fun w => X.p_op (hm w.1).choose_spec w.2 (hU w).1 (hU ⟨t w.1, _⟩).1 (hU w) (hU ⟨t w.1, _⟩)⟩
  have := hm x.1
  rw [Subtype.mk.inj e] at this
  exact Subtype.ext (this.choose_spec.src (hm y.1).choose_spec)

end ArtinSoluble.X.Fr.LevelHomologicalAlgebra
