import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.GaloisAction
import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.DefiningProperties
import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.ChangeOfUniformiser
set_option autoImplicit false
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain CategoryTheory Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}

theorem Lev.rhoA (L : Lev W0 f cc) (u : LevelSubgroup D n cc) :
    (letI := imageRingAlgebra f; twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u =
      ((epsA f u.1 : (chS f).rangeˣ) : (chS f).range) •
        LinearMap.baseChange (chS f).range (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (L.twA.1 u))) := by
  letI := imageRingAlgebra f
  unfold twistedWeightModuleRep twRep
  rw [dif_pos ⟨L.twA.2.1, L.twA.2.2⟩]
  show twAct (DescendedBasicLattice c W0) (chS f).range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) u = _
  unfold twAct
  rw [dif_pos (L.twA.1 u)]

structure GaloisElementData (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) (γ : AbsGaloisRat) (hγ : GalK D γ)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) : Prop where
  lev : Lev W0 f cc
  ad : AdExt D γ hγ a
  perm : IsPermV D W0 γ hγ P
  hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0
  sub : ∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc
  neb : ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (gA D a γ v) = invNebentypusAtPoint f v

variable {γ : AbsGaloisRat} {hγ : GalK D γ} {hγ' : GalK D γ⁻¹} {a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K}
  {P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)}

theorem GaloisElementData.stab (X : GaloisElementData W0 f cc γ hγ a P) (u : FiniteAdelicGL₁₁ D) : gA D a γ u ∈ LevelSubgroup D n cc ↔ u ∈ LevelSubgroup D n cc :=
  (ArtinGalois.Fam.galStab_holds B D n cc γ hγ a X.ad X.sub u).symm

theorem GaloisElementData.pointNebentypusUnit_galois_invariant (X : GaloisElementData W0 f cc γ hγ a P) (v : FiniteAdelicGL₁₁ D) (hv : v ∈ LevelSubgroup D n cc) :
    epsA f (gA D a γ v) = epsA f v :=
  Units.ext (Subtype.ext (congrArg Units.val (X.neb v hv)))

theorem GaloisElementData.hQ (X : GaloisElementData W0 f cc γ hγ a P) :
    letI := imageRingAlgebra f
    ∀ (v u : LevelSubgroup D n cc), gA D a γ v.1 = u.1 → ∀ x,
      LinearMap.baseChange (chS f).range ((P.restrictScalars c.O).restrict X.hP)
        (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) v x) =
        twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u
          (LinearMap.baseChange (chS f).range ((P.restrictScalars c.O).restrict X.hP) x) := by
  letI := imageRingAlgebra f
  intro v u huv x
  rw [X.lev.rhoA, X.lev.rhoA]
  have hcomp : ((P.restrictScalars c.O).restrict X.hP) ∘ₗ
      (((WeylModulePadicRepresentation (WFb W0) (pPart D v.1)).restrictScalars c.O).restrict (X.lev.twA.1 v)) =
      (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (X.lev.twA.1 u)) ∘ₗ
        ((P.restrictScalars c.O).restrict X.hP) :=
    LinearMap.ext fun y => Subtype.ext (by
      show P (WeylModulePadicRepresentation (WFb W0) (pPart D v.1) y.1) = WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (P y.1)
      rw [ArtinGalois.Fam.galVRep_holds B D W0 γ hγ a P v.1 X.ad X.perm y.1, huv])
  have hn : epsA f u.1 = epsA f v.1 := by rw [← huv]; exact X.pointNebentypusUnit_galois_invariant v.1 v.2
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul, hn, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply]

theorem GaloisElementData.fn (X : GaloisElementData W0 f cc γ hγ a P)
    {φ : (letI := imageRingAlgebra f; Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)) ⟶
        TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (hφ : (letI := imageRingAlgebra f; FiniteModelHeckeGalois.IsGalOpW W0 cc (epsA f) γ hγ hγ' φ)) :
    letI := imageRingAlgebra f
    ∀ F g, (φ.hom.toLinearMap F).1 (gA D a γ g) =
      LinearMap.baseChange (chS f).range ((P.restrictScalars c.O).restrict X.hP) (F.1 g) :=
  hφ a P X.hP X.ad.1 X.ad.2 X.perm

theorem GaloisElementData.rn_op (X : GaloisElementData W0 f cc γ hγ a P) {I : ℕ → Ideal (chS f).range}
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (ho : ∀ m, OpenId (aI f I m))
    {φ : (letI := imageRingAlgebra f; Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)) ⟶
        TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (hφ : (letI := imageRingAlgebra f; FiniteModelHeckeGalois.IsGalOpW W0 cc (epsA f) γ hγ hγ' φ))
    {w w' : RamanujanSelberg.Pl D.K} {ψw : w.adicCompletion D.K ≃+* w'.adicCompletion D.K} (hm : ArtinGaloisProofs.GaloisPOperator.Move a γ hγ w w' ψw)
    (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (k : ℕ)
    {ψ ψ' : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (h : (letI := imageRingAlgebra f; IsPosK D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) w k (monoidActionOverImage W0 f) ψ))
    (h' : (letI := imageRingAlgebra f; IsPosK D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) w' k (monoidActionOverImage W0 f) ψ')) :
    letI := imageRingAlgebra f
    groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D ψ ≫ groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φ := by
  letI := imageRingAlgebra f
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hw
  obtain ⟨e, he⟩ := (eUnif_holds B D i n w hi).1
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag w (fun j' : Fin D.N => if j'.val < k then (if Str D w then e (D.unif i n) else (e (D.unif i n))⁻¹) else 1)
    (fun j => by split_ifs <;> simp [ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne e])
  have hg : ArtinGaloisProofs.AuxiliaryPlaceOperator.Good D w k t := ⟨n, i, hi, e, he, ht⟩
  have hg' := ArtinGaloisProofs.GaloisPOperator.rn_good hm hw hg
  have hw' : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w' := (ArtinGaloisProofs.LevelGaloisStability.In_iff hm.rel _).2 hw
  have hdc : IsDoubleCosetOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) t (monoidActionOverImage W0 f) ψ :=
    h n i hi e he t (by convert ht using 4)
  have hdc' : IsDoubleCosetOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) (gA D a γ t) (monoidActionOverImage W0 f) ψ' := by
    obtain ⟨n1, j1, hj1, e1, he1, hl1⟩ := hg'
    exact h' n1 j1 hj1 e1 he1 _ (by convert hl1 using 4)
  obtain ⟨Rs, hRs, -⟩ := reps (n := n) X.lev.hcc t
  refine (ArtinGaloisProofs.GaloisPOperator.cochain_comm (gK D γ⁻¹ hγ') φ ψ ψ' (1 : (chS f).range) fun F => ?_).trans (one_smul _ _)
  rw [one_smul]
  refine ArtinGaloisProofs.GaloisPOperator.fn_comm_of_doubleCoset_conj (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ) _ X.stab φ.hom.toLinearMap (X.fn hφ) ⟨Rs, hRs⟩ hdc hdc'
    (fun u hu u' hu' x => ?_) F
  refine detect W0 hI norm_p _ _ fun m => ?_
  have hmact : ∀ (y : FiniteAdelicGL₁₁ D) z, coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) (monoidActionOverImage W0 f y z) =
      positiveMonoidAction D c W0 n (aI f I m) y (coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) z) := by
    intro y z
    rw [phm_monoidAction_eq_smul]
    exact (coefficientChangeMap_smul _ _).trans (congrArg _ (coefficientChangeMap_scaledAction _ _ _))
  have hop := X.lev.opHyp (I := I) (ho m)
  have hnebm : ∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n (aI f I m) (gA D a γ v) = inverseNebentypus D c n (aI f I m) v := fun v hv => by
    rw [← pointReduction_inverseNebentypusUnit (I := I) m (gA D a γ v), ← pointReduction_inverseNebentypusUnit (I := I) m v]
    exact congrArg _ (X.pointNebentypusUnit_galois_invariant v hv)
  rw [hmact, coefficientChangeMap_baseChange]
  refine Eq.trans ?_ ((coefficientChangeMap_baseChange _ _).trans (congrArg _ (hmact _ _))).symm
  show positiveMonoidAction D c W0 n (aI f I m) (gA D a γ (u * t * u')) _ = _
  rw [map_mul, map_mul, ArtinGaloisProofs.AuxiliaryPlaceOperator.cmp eUnif_holds resOne_holds hop hw k hg ⟨u, hu⟩ ⟨u', hu'⟩,
    ArtinGaloisProofs.AuxiliaryPlaceOperator.cmp eUnif_holds resOne_holds hop hw' k hg' ⟨_, (X.stab u).2 hu⟩ ⟨_, (X.stab u').2 hu'⟩]
  exact (ArtinGaloisProofs.GaloisOperatorOnForms.baseChange_comm_coefficientModuleRep X.hP hop.2.2 hnebm (fun v _ y _ => galVRep_holds B D W0 γ hγ a P v X.ad X.perm y)
    _ _ (by simp only [Subgroup.coe_mul, map_mul]) _).symm

theorem GaloisElementData.p_op (X : GaloisElementData W0 f cc γ hγ a P)
    {φ : (letI := imageRingAlgebra f; Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)) ⟶
        TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (hφ : (letI := imageRingAlgebra f; FiniteModelHeckeGalois.IsGalOpW W0 cc (epsA f) γ hγ hγ' φ))
    {w w' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}} {ψw : w.1.adicCompletion D.K ≃+* w'.1.adicCompletion D.K}
    (hm : ArtinGaloisProofs.GaloisPOperator.Move a γ hγ w.1 w'.1 ψw) {π : w.1.adicCompletion D.K} {π' : w'.1.adicCompletion D.K}
    (hπ : IsUnif π) (hπ' : IsUnif π')
    {ψ ψ' : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (h : (letI := imageRingAlgebra f; IsUpOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) w.1 π (zRg D c W0 (chS f).range w.1 π) ψ))
    (h' : (letI := imageRingAlgebra f; IsUpOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) w'.1 π' (zRg D c W0 (chS f).range w'.1 π') ψ')) :
    letI := imageRingAlgebra f
    groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φ ≫ cochainMapOfHom D ψ' =
      (((mu f w' (π' / ψw π))⁻¹ : (chS f).rangeˣ) : (chS f).range) •
        (cochainMapOfHom D ψ ≫ groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φ) := by
  letI := imageRingAlgebra f
  have hp := ArtinGaloisProofs.LevelGaloisStability.p_mem w.2
  have hp' := ArtinGaloisProofs.LevelGaloisStability.p_mem w'.2
  have hπφ := ArtinGaloisProofs.GaloisPOperator.unif_map ψw hπ
  have hπ0 := ArtinGaloisProofs.GaloisPOperator.unif_ne0 hπ
  have hπ1 := ArtinGaloisProofs.GaloisPOperator.unif_ne0 hπφ
  have hπ2 := ArtinGaloisProofs.GaloisPOperator.unif_ne0 hπ'
  have hx : Valued.v (π' / ψw π) = 1 := by
    rw [map_div₀, show Valued.v π' = _ from hπ', show Valued.v (ψw π) = _ from hπφ, div_self WithZero.exp_ne_zero]
  have hu : dE w'.1 (π' / ψw π) ∈ LevelSubgroup D n cc := diagonalElement_mem_levelSubgroup w'.2 hx
  have ht := isLocAt_diagonalElement (D := D) (w := w.1) hπ0
  have ht1 := ArtinGaloisProofs.GaloisPOperator.isLocAt_gA_diagonal hm (n := n) (Or.inl w.2) _ hπ0 ht
  have ht2 : IsLocAt D w'.1 (Matrix.diagonal (ArtinGaloisProofs.GaloisPOperator.dd w'.1 (fun j => j ≠ lastIndex₂ D) π'))
      (dE w'.1 (π' / ψw π) * gA D a γ (dE w.1 π)) := by
    rw [← loc_unique (isLocAt_diagonalElement hπ1) ht1, ← diagonalElement_mul₂ (v1_ne hx) hπ1, div_mul_cancel₀ _ hπ1]
    exact isLocAt_diagonalElement hπ2
  rw [ArtinGaloisProofs.GaloisPOperator.diagonal_dd_ne_lastN] at ht ht2
  refine ArtinGaloisProofs.GaloisPOperator.cochain_comm (gK D γ⁻¹ hγ') φ ψ ψ' _ fun F => ?_
  have hV : ∀ v x, P (WeylModulePadicRepresentation (WFb W0) (pPart D v) x) = WeylModulePadicRepresentation (WFb W0) (pPart D (gA D a γ v)) (P x) :=
    fun v x => galVRep_holds B D W0 γ hγ a P v X.ad X.perm x
  obtain ⟨Rs, hR1, hR2⟩ := reps (n := n) X.lev.hcc (dE w.1 π)
  refine ArtinGaloisProofs.GaloisPOperator.fn_eq_smul_of_dct_conj (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ) _ X.stab X.hQ φ.hom.toLinearMap (X.fn hφ) hu ⟨Rs, hR1, hR2⟩
    (h.2 _ ht) (h'.2 _ ht2) (fun x => ?_) F
  have m1 : ∀ y ∈ DescendedBasicLattice c W0, ((lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ π)⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D (dE w.1 π))) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => normalisedDiagonalPreservesLattice_holds D c W0 ⟨w.1, hp⟩ π (pPart D (dE w.1 π)) w.2 hπ
      ⟨fun v hv => ht.2 v.1 fun e => hv (Subtype.ext e), ht.1⟩ y hy
  have m2 : ∀ y ∈ DescendedBasicLattice c W0,
      ((lowestWeightEigenvalue (basic D) ⟨w'.1, hp'⟩ π')⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D (dE w'.1 (π' / ψw π) * gA D a γ (dE w.1 π)))) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => normalisedDiagonalPreservesLattice_holds D c W0 ⟨w'.1, hp'⟩ π' _ w'.2 hπ'
      ⟨fun v hv => ht2.2 v.1 fun e => hv (Subtype.ext e), ht2.1⟩ y hy
  have einv : epsA f (dE w'.1 (π' / ψw π))⁻¹ = (epsA f (dE w'.1 (π' / ψw π)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← X.lev.pointNebentypusUnit_mul _ _ (inv_mem hu) hu, inv_mul_cancel]
    have h1 := X.lev.pointNebentypusUnit_mul 1 1 (one_mem _) (one_mem _)
    rw [one_mul] at h1
    exact mul_eq_left.1 h1.symm
  have hr : (lowestWeightEigenvalue (basic D) ⟨w'.1, hp'⟩ π')⁻¹ =
      ((((rE c w' (π' / ψw π))⁻¹ : c.Oˣ) : c.O) : Ql B.p) * (lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ π)⁻¹ := by
    have h0 : ((((rE c w' (π' / ψw π))⁻¹ : c.Oˣ) : c.O) : Ql B.p) = ((rE c w' (π' / ψw π) : c.O) : Ql B.p)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      exact congrArg Subtype.val (Units.inv_mul (rE c w' (π' / ψw π)))
    rw [h0, normPowerScalar_spec c w' hx, ArtinGaloisProofs.GaloisPOperator.lowestWeightEigenvalue_NmQ, ArtinGaloisProofs.GaloisPOperator.lowestWeightEigenvalue_NmQ, ← mul_inv, ← mul_zpow,
      ← ArtinGaloisProofs.GaloisPOperator.NmQ_ringEquiv (w := ⟨w.1, hp⟩) (w' := ⟨w'.1, hp'⟩) ψw π, ← ArtinGaloisProofs.GaloisPOperator.NmQ_mul, div_mul_cancel₀ _ hπ1]
  rw [X.lev.rhoA]
  unfold zRg
  rw [dif_pos hp, dif_pos hp', ArtinGaloisProofs.GaloisPOperator.epsilon_isZ_eq_pPart hp π ht, ArtinGaloisProofs.GaloisPOperator.epsilon_isZ_eq_pPart hp' π' ht2]
  unfold scAct
  rw [dif_pos m1, dif_pos m2, einv]
  unfold mu
  rw [mul_inv, ← map_inv, Units.val_mul, Units.coe_map]
  simp only [LinearMap.smul_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [← LinearMap.comp_apply (LinearMap.baseChange _ _), ← LinearMap.baseChange_comp,
    ← LinearMap.comp_apply (LinearMap.baseChange _ _), ← LinearMap.baseChange_comp,
    ← LinearMap.comp_apply (LinearMap.baseChange _ _) (LinearMap.baseChange _ _), ← LinearMap.baseChange_comp]
  rw [mul_smul, algebraMap_smul, ← LinearMap.smul_apply (((rE c w' (π' / ψw π))⁻¹ : c.Oˣ) : c.O), ← LinearMap.baseChange_smul]
  refine congrArg (_ • ·) (LinearMap.congr_fun (congrArg (LinearMap.baseChange _) (LinearMap.ext fun y => Subtype.ext ?_)) x)
  show WeylModulePadicRepresentation (WFb W0) (pPart D (dE w'.1 (π' / ψw π))⁻¹)
      (((lowestWeightEigenvalue (basic D) ⟨w'.1, hp'⟩ π')⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D (dE w'.1 (π' / ψw π) * gA D a γ (dE w.1 π)))) (P y.1)) =
    ((((rE c w' (π' / ψw π))⁻¹ : c.Oˣ) : c.O) : Ql B.p) • P (((lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ π)⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D (dE w.1 π))) y.1)
  have hmul : pPart D (dE w'.1 (π' / ψw π))⁻¹ * pPart D (dE w'.1 (π' / ψw π) * gA D a γ (dE w.1 π)) =
      pPart D (gA D a γ (dE w.1 π)) :=
    funext fun v => by show atW D v.1 _ * atW D v.1 _ = atW D v.1 _; rw [← map_mul, inv_mul_cancel_left]
  simp only [LinearMap.smul_apply, map_smul]
  rw [hV, hr, mul_smul, ← hmul, map_mul]
  rfl

end ArtinGaloisProofs.OperatorsCoefficientChange
