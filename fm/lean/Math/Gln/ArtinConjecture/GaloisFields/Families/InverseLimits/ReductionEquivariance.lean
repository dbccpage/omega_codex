import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.GroupElementsCongruence
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitCochains

variable {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ)

abbrev MM (I : Ideal (LevelWeightDiamondAlgebra D c n)) : Type := LatticeCoefficientModule D c W0 n I

theorem quotientReduction_mk {I J : Ideal (LevelWeightDiamondAlgebra D c n)} (h : I ≤ J) (x : LevelWeightDiamondAlgebra D c n) :
    levelQuotientReduction₂ h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := rfl

theorem moduleReduction_tmul {I J : Ideal (LevelWeightDiamondAlgebra D c n)} (h : I ≤ J) (a : LevelWeightDiamondAlgebra D c n ⧸ I) (v : DescendedBasicLattice c W0) :
    coefficientModuleReduction W0 h (a ⊗ₜ v) = levelQuotientReduction₂ h a ⊗ₜ v := rfl

theorem moduleReduction_surjective {I J : Ideal (LevelWeightDiamondAlgebra D c n)} (h : I ≤ J) : Function.Surjective (coefficientModuleReduction W0 h) :=
  LinearMap.rTensor_surjective (DescendedBasicLattice c W0) (Ideal.Quotient.factor_surjective h)

theorem moduleReduction_trans {I J K : Ideal (LevelWeightDiamondAlgebra D c n)} (h1 : I ≤ J) (h2 : J ≤ K) (m : MM D c W0 n I) :
    coefficientModuleReduction W0 h2 (coefficientModuleReduction W0 h1 m) = coefficientModuleReduction W0 (h1.trans h2) m := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a v =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [moduleReduction_tmul, quotientReduction_mk]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem inverseNebentypus_val (I : Ideal (LevelWeightDiamondAlgebra D c n)) (u : FiniteAdelicGL₁₁ D) :
    (inverseNebentypus D c n I u : LevelWeightDiamondAlgebra D c n ⧸ I) = Ideal.Quotient.mk I (gam D c n ((normDetCharacter D u)⁻¹, (logLowerBlockDet D n u)⁻¹)) := rfl

theorem qB_inverseNebentypus {I J : Ideal (LevelWeightDiamondAlgebra D c n)} (h : I ≤ J) (u : FiniteAdelicGL₁₁ D) :
    levelQuotientReduction₂ h (inverseNebentypus D c n I u : LevelWeightDiamondAlgebra D c n ⧸ I) = inverseNebentypus D c n J u := rfl

abbrev tA (I : Ideal (LevelWeightDiamondAlgebra D c n)) (u : LevelSubgroup D n cc) : MM D c W0 n I →ₗ[LevelWeightDiamondAlgebra D c n ⧸ I] MM D c W0 n I :=
  twAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ I) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n I u.1) u

abbrev IsMultiplicativeModIdeal (I : Ideal (LevelWeightDiamondAlgebra D c n)) : Prop :=
  tA D c W0 n cc I 1 = 1 ∧ ∀ u v, tA D c W0 n cc I (u * v) = tA D c W0 n cc I u * tA D c W0 n cc I v

theorem coefficientModuleRep_pos {I : Ideal (LevelWeightDiamondAlgebra D c n)} (h : IsMultiplicativeModIdeal D c W0 n cc I) (u : LevelSubgroup D n cc) :
    coefficientModuleRep D c W0 n I cc u = tA D c W0 n cc I u := by
  rw [coefficientModuleRep, twRep, dif_pos h]
  rfl

theorem coefficientModuleRep_neg {I : Ideal (LevelWeightDiamondAlgebra D c n)} (h : ¬ IsMultiplicativeModIdeal D c W0 n cc I) (u : LevelSubgroup D n cc) :
    coefficientModuleRep D c W0 n I cc u = 1 := by
  rw [coefficientModuleRep, twRep, dif_neg h]
  rfl

abbrev Pres (u : LevelSubgroup D n cc) : Prop := ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (pPart D u.1) x ∈ DescendedBasicLattice c W0

theorem twistedAction_eq_zero_of_not_preserves {u : LevelSubgroup D n cc} (h : ¬ Pres D c W0 n cc u) (I : Ideal (LevelWeightDiamondAlgebra D c n)) : tA D c W0 n cc I u = 0 :=
  dif_neg h

theorem twistedAction_tmul {u : LevelSubgroup D n cc} (h : Pres D c W0 n cc u) (I : Ideal (LevelWeightDiamondAlgebra D c n)) (a : LevelWeightDiamondAlgebra D c n ⧸ I) (v : DescendedBasicLattice c W0) :
    tA D c W0 n cc I u (a ⊗ₜ v) =
      ((inverseNebentypus D c n I u.1 : LevelWeightDiamondAlgebra D c n ⧸ I) * a) ⊗ₜ[c.O] (⟨WeylModulePadicRepresentation (WFb W0) (pPart D u.1) v.1, h _ v.2⟩ : DescendedBasicLattice c W0) := by
  rw [tA, twAct, dif_pos (show ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (pPart D u.1) x ∈ DescendedBasicLattice c W0 from h), LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

theorem qM_tA_comm {I J : Ideal (LevelWeightDiamondAlgebra D c n)} (h : I ≤ J) (u : LevelSubgroup D n cc) (m : MM D c W0 n I) :
    coefficientModuleReduction W0 h (tA D c W0 n cc I u m) = tA D c W0 n cc J u (coefficientModuleReduction W0 h m) := by
  by_cases hu : Pres D c W0 n cc u
  · induction m using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a v => rw [twistedAction_tmul D c W0 n cc hu, moduleReduction_tmul, moduleReduction_tmul, twistedAction_tmul D c W0 n cc hu, map_mul, qB_inverseNebentypus]
    | add x y hx hy => simp only [map_add, hx, hy]
  · rw [twistedAction_eq_zero_of_not_preserves D c W0 n cc hu, twistedAction_eq_zero_of_not_preserves D c W0 n cc hu, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem isMultiplicativeModIdeal_mono {I J : Ideal (LevelWeightDiamondAlgebra D c n)} (h : I ≤ J) (hA : IsMultiplicativeModIdeal D c W0 n cc I) : IsMultiplicativeModIdeal D c W0 n cc J := by
  constructor
  · refine LinearMap.ext fun m => ?_
    obtain ⟨m, rfl⟩ := moduleReduction_surjective D c W0 n h m
    rw [← qM_tA_comm, hA.1, Module.End.one_apply, Module.End.one_apply]
  · intro u v
    refine LinearMap.ext fun m => ?_
    obtain ⟨m, rfl⟩ := moduleReduction_surjective D c W0 n h m
    rw [Module.End.mul_apply, ← qM_tA_comm, ← qM_tA_comm, ← qM_tA_comm, hA.2, Module.End.mul_apply]

theorem pPart_one : pPart D ((1 : LevelSubgroup D n cc).1) = 1 := funext fun w => map_one (atW D w.1)

theorem pPart_mul (u v : LevelSubgroup D n cc) : pPart D (u * v).1 = pPart D u.1 * pPart D v.1 :=
  funext fun w => map_mul (atW D w.1) u.1 v.1

theorem vRep_pPart_one (x : AmbientWeightTensorSpace (WFb W0)) : WeylModulePadicRepresentation (WFb W0) (pPart D ((1 : LevelSubgroup D n cc).1)) x = x := by
  rw [pPart_one, map_one, Module.End.one_apply]

theorem weightRep_pPart_mul (u v : LevelSubgroup D n cc) (x : AmbientWeightTensorSpace (WFb W0)) :
    WeylModulePadicRepresentation (WFb W0) (pPart D (u * v).1) x = WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (WeylModulePadicRepresentation (WFb W0) (pPart D v.1) x) := by
  rw [pPart_mul, map_mul, Module.End.mul_apply]

theorem freeV : Module.Free c.O (DescendedBasicLattice c W0) ∧ Module.Finite c.O (DescendedBasicLattice c W0) :=
  ⟨(descendedLatticeFreeSpanning_holds D c W0).1, (descendedLatticeFreeSpanning_holds D c W0).2.1⟩

theorem scalar_eq (I : Ideal (LevelWeightDiamondAlgebra D c n)) [Nontrivial (MM D c W0 n I)] (a b : LevelWeightDiamondAlgebra D c n ⧸ I)
    (h : ∀ v : DescendedBasicLattice c W0, a ⊗ₜ[c.O] v = b ⊗ₜ[c.O] v) : a = b := by
  have := (freeV D c W0).1
  let bV := Module.Free.chooseBasis c.O (DescendedBasicLattice c W0)
  cases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex c.O (DescendedBasicLattice c W0)) with
  | inl he =>
    have : Subsingleton (DescendedBasicLattice c W0) := bV.repr.toEquiv.subsingleton
    exfalso
    obtain ⟨x, hx⟩ := exists_ne (0 : MM D c W0 n I)
    refine hx ?_
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  | inr hn =>
    obtain ⟨i⟩ := hn
    have e := congrArg (fun z => TensorProduct.rid c.O (LevelWeightDiamondAlgebra D c n ⧸ I)
      (LinearMap.lTensor (LevelWeightDiamondAlgebra D c n ⧸ I) (bV.coord i) z)) (h (bV i))
    simpa using e

theorem isMultiplicativeModIdeal_aFree_of_aK {k : ℕ} (hk : k ≠ 0) [Nontrivial (MM D c W0 n (aK D c n j k))]
    (hA : IsMultiplicativeModIdeal D c W0 n cc (aK D c n j k)) : IsMultiplicativeModIdeal D c W0 n cc (aFree D c n j) := by
  have hp : ∀ u, Pres D c W0 n cc u := fun u => by
    by_contra hu
    have e := hA.2 u u⁻¹
    rw [mul_inv_cancel, hA.1, twistedAction_eq_zero_of_not_preserves D c W0 n cc hu, zero_mul] at e
    obtain ⟨x, hx⟩ := exists_ne (0 : MM D c W0 n (aK D c n j k))
    exact hx (by simpa using LinearMap.congr_fun e x)
  have l1 : ∀ v : DescendedBasicLattice c W0,
      (⟨WeylModulePadicRepresentation (WFb W0) (pPart D ((1 : LevelSubgroup D n cc).1)) v.1, hp 1 _ v.2⟩ : DescendedBasicLattice c W0) = v :=
    fun v => Subtype.ext (vRep_pPart_one D W0 n cc v.1)
  have e1 : (inverseNebentypus D c n (aK D c n j k) (1 : LevelSubgroup D n cc).1 : LevelWeightDiamondAlgebra D c n ⧸ aK D c n j k) = 1 := by
    refine scalar_eq D c W0 n _ _ _ fun v => ?_
    have e := LinearMap.congr_fun hA.1 ((1 : LevelWeightDiamondAlgebra D c n ⧸ aK D c n j k) ⊗ₜ[c.O] v)
    rw [twistedAction_tmul D c W0 n cc (hp 1), l1, mul_one, Module.End.one_apply] at e
    exact e
  have e2 : ∀ u v : LevelSubgroup D n cc, (inverseNebentypus D c n (aK D c n j k) (u * v).1 : LevelWeightDiamondAlgebra D c n ⧸ aK D c n j k) =
      inverseNebentypus D c n (aK D c n j k) u.1 * inverseNebentypus D c n (aK D c n j k) v.1 := fun u v => by
    refine scalar_eq D c W0 n _ _ _ fun w => ?_
    let w' : DescendedBasicLattice c W0 := ⟨WeylModulePadicRepresentation (WFb W0) (pPart D ((u * v)⁻¹).1) w.1, hp _ _ w.2⟩
    have e := LinearMap.congr_fun (hA.2 u v) ((1 : LevelWeightDiamondAlgebra D c n ⧸ aK D c n j k) ⊗ₜ[c.O] w')
    rw [Module.End.mul_apply, twistedAction_tmul D c W0 n cc (hp (u * v)), twistedAction_tmul D c W0 n cc (hp v),
      twistedAction_tmul D c W0 n cc (hp u), mul_one, mul_one] at e
    have w1 : (⟨WeylModulePadicRepresentation (WFb W0) (pPart D (u * v).1) w'.1, hp _ _ w'.2⟩ : DescendedBasicLattice c W0) = w := Subtype.ext (by
      show WeylModulePadicRepresentation (WFb W0) (pPart D (u * v).1) (WeylModulePadicRepresentation (WFb W0) (pPart D ((u * v)⁻¹).1) w.1) = w.1
      rw [← weightRep_pPart_mul, mul_inv_cancel, vRep_pPart_one])
    have w2 : (⟨WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (WeylModulePadicRepresentation (WFb W0) (pPart D v.1) w'.1), hp u _ (hp v _ w'.2)⟩ : DescendedBasicLattice c W0) = w :=
      (Subtype.ext (weightRep_pPart_mul D W0 n cc u v w'.1).symm).trans w1
    rw [w1, w2] at e
    exact e
  have f1 : (inverseNebentypus D c n (aFree D c n j) (1 : LevelSubgroup D n cc).1 : AA D c n j) = 1 := by
    rw [inverseNebentypus_val] at e1
    have := gam_inj D c n j hk _ 1 (e1.trans (by simp only [map_one]))
    simpa only [map_one, inverseNebentypus_val] using this
  have f2 : ∀ u v : LevelSubgroup D n cc, (inverseNebentypus D c n (aFree D c n j) (u * v).1 : AA D c n j) =
      inverseNebentypus D c n (aFree D c n j) u.1 * inverseNebentypus D c n (aFree D c n j) v.1 := fun u v => by
    have e := e2 u v
    rw [inverseNebentypus_val, inverseNebentypus_val, inverseNebentypus_val, ← map_mul, ← map_mul (gam D c n)] at e
    rw [inverseNebentypus_val, inverseNebentypus_val, inverseNebentypus_val, ← map_mul, ← map_mul (gam D c n)]
    exact gam_inj D c n j hk _ _ e
  refine ⟨LinearMap.ext fun m => ?_, fun u v => LinearMap.ext fun m => ?_⟩
  · induction m using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a v => rw [twistedAction_tmul D c W0 n cc (hp 1), l1, f1, one_mul, Module.End.one_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction m using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a w =>
      rw [Module.End.mul_apply, twistedAction_tmul D c W0 n cc (hp (u * v)), twistedAction_tmul D c W0 n cc (hp v),
        twistedAction_tmul D c W0 n cc (hp u), f2, mul_assoc]
      exact congrArg _ (Subtype.ext (weightRep_pPart_mul D W0 n cc u v w.1))
    | add x y hx hy => simp only [map_add, hx, hy]

theorem qM_coefficientModuleRep (k : ℕ) (u : LevelSubgroup D n cc) (m : MM D c W0 n (aFree D c n j)) :
    coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) (coefficientModuleRep D c W0 n (aFree D c n j) cc u m) =
      coefficientModuleRep D c W0 n (aK D c n j k) cc u (coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) m) := by
  cases subsingleton_or_nontrivial (MM D c W0 n (aK D c n j k)) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    by_cases hA : IsMultiplicativeModIdeal D c W0 n cc (aFree D c n j)
    · rw [coefficientModuleRep_pos D c W0 n cc hA, coefficientModuleRep_pos D c W0 n cc (isMultiplicativeModIdeal_mono D c W0 n cc (freeIdeal_le_indexedIdeal D c n j k) hA)]
      exact qM_tA_comm D c W0 n cc _ u m
    · have hk : k ≠ 0 := by
        rintro rfl
        obtain ⟨x, hx⟩ := exists_ne (0 : MM D c W0 n (aK D c n j 0))
        refine hx ?_
        have : Subsingleton (LevelWeightDiamondAlgebra D c n ⧸ aK D c n j 0) :=
          Ideal.Quotient.subsingleton_iff.2 (by simp [aK, Ideal.span_singleton_one])
        rw [← one_smul (LevelWeightDiamondAlgebra D c n ⧸ aK D c n j 0) x, Subsingleton.elim (1 : LevelWeightDiamondAlgebra D c n ⧸ aK D c n j 0) 0, zero_smul]
      rw [coefficientModuleRep_neg D c W0 n cc hA,
        coefficientModuleRep_neg D c W0 n cc (fun h' => hA (isMultiplicativeModIdeal_aFree_of_aK D c W0 n j cc hk h'))]
      rfl

end ArtinGaloisProofs.InverseLimitCochains
