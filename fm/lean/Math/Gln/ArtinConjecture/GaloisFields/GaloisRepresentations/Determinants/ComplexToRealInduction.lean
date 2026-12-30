import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.DeterminantOfInduction
open ArtinGalois.Par

theorem realDet_add (P Q : RealParameter₄) : detReal (P + Q) = ((detReal P).1 * (detReal Q).1, (detReal P).2 + (detReal Q).2) := by
  unfold detReal; simp [Multiset.map_add, Multiset.prod_add, Multiset.sum_add]

theorem realDet_zero : detReal 0 = (1, 0) := by unfold detReal; simp

theorem realDet_sum {ι : Type} (s : Finset ι) (X : ι → RealParameter₄) :
    detReal (∑ i ∈ s, X i) = (∏ i ∈ s, (detReal (X i)).1, ∑ i ∈ s, (detReal (X i)).2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realDet_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, realDet_add, ih, Finset.prod_insert ha, Finset.sum_insert ha]

theorem complexDet_add (P Q : ComplexParameter₅) : detComplex (P + Q) = detComplex P + detComplex Q := by unfold detComplex; simp

theorem complexDet_sum {ι : Type} (s : Finset ι) (X : ι → ComplexParameter₅) : detComplex (∑ i ∈ s, X i) = ∑ i ∈ s, detComplex (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [detComplex]
  | insert a s ha ih => rw [Finset.sum_insert ha, complexDet_add, ih, Finset.sum_insert ha]

theorem neg_one_pow_natAbs_eq_negOnePow (k : ℤ) : (-1 : ℤ) ^ k.natAbs = ((k.negOnePow : ℤˣ) : ℤ) := by
  rw [← Int.coe_negOnePow_natCast, Int.natCast_natAbs, Int.negOnePow_abs]

theorem detR_weilInductionComplexReal_one (a : ℤ × ℂ) :
    detReal (((SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re))) = (-((a.1.negOnePow : ℤˣ) : ℤ), 2 * a.2) := by
  unfold SymmetricPowerDeduction.RI.D detReal
  split_ifs with h
  · simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_singleton, Sum.elim_inr]
    refine Prod.ext ?_ ?_
    · simp only [PNat.mk_coe, pow_succ, neg_one_pow_natAbs_eq_negOnePow]; ring
    · simp only [Complex.re_add_im]
  · have h0 : a.1 = 0 := by omega
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton, Sum.elim_inl, h0, Int.negOnePow_zero]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Complex.re_add_im]; ring

theorem detR_weilInductionComplexReal (P : ComplexParameter₅) :
    detReal (AutomorphicRepresentationsGL.weilInductionComplexReal P) = ((-1) ^ Multiset.card P * (((detComplex P).1.negOnePow : ℤˣ) : ℤ), 2 * (detComplex P).2) := by
  induction P using Multiset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.weilInductionComplexReal, realDet_zero, detComplex]
  | cons a P ih =>
    have e1 : AutomorphicRepresentationsGL.weilInductionComplexReal (a ::ₘ P) = ((SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) + AutomorphicRepresentationsGL.weilInductionComplexReal P := by
      unfold AutomorphicRepresentationsGL.weilInductionComplexReal; rw [Multiset.cons_bind]
    rw [e1, realDet_add, detR_weilInductionComplexReal_one, ih]
    unfold detComplex
    rw [Multiset.sum_cons, Multiset.card_cons]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Int.negOnePow_add, Units.val_mul, pow_succ]; ring
    · simp only [Prod.snd_add]; ring
end ArtinGaloisProofs.DeterminantOfInduction
