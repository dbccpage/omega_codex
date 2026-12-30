import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.ExponentialParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open NumberField.InfinitePlace.Completion

theorem realDet_zero_eq : detReal (0 : RealParameter₄) = (1, 0) := by simp [detReal]

theorem realDet_finset_sum {ι' : Type} (s : Finset ι') (P : ι' → RealParameter₄) :
    detReal (∑ i ∈ s, P i) = (∏ i ∈ s, (detReal (P i)).1, ∑ i ∈ s, (detReal (P i)).2) := by
  induction s using Finset.induction_on with
  | empty => simp [realDet_zero_eq]
  | insert a s ha ih => rw [Finset.sum_insert ha, ArtinGaloisProofs.MonomialFamilySmallness.realDet_add₂, ih, Finset.prod_insert ha, Finset.sum_insert ha]

theorem realDet_singleton_inl (e : Bool) (t x : ℝ) :
    detReal {((Sum.inl (e, t) : SymmetricPowerDeduction.RI), x)} = (if e then -1 else 1, (x : ℂ) + t * I) := by
  simp [detReal]

theorem realDet_weilInduction (k : ℤ) (t x : ℝ) :
    detReal (AutomorphicRepresentationsGL.weilInductionComplexReal {(k, (t : ℂ) * I + x)}) = ((-1) ^ (k.natAbs + 1), 2 * ((x : ℂ) + t * I)) := by
  simp only [AutomorphicRepresentationsGL.weilInductionComplexReal, Multiset.singleton_bind, SymmetricPowerDeduction.RI.D]
  split_ifs with h
  · simp [detReal]
  · have : k.natAbs = 0 := by omega
    simp [detReal, this]; ring

theorem dim_finsum {ι' : Type} (s : Finset ι') (P : ι' → RealParameter₄) :
    ((∑ i ∈ s, P i).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = ∑ i ∈ s, ((P i).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

theorem dim_inl (e : Bool) (t x : ℝ) : (({((Sum.inl (e, t) : SymmetricPowerDeduction.RI), x)} : RealParameter₄).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 1 := by
  simp [SymmetricPowerDeduction.RI.dim]

theorem dim_ind (k : ℤ) (t x : ℝ) :
    ((AutomorphicRepresentationsGL.weilInductionComplexReal {(k, (t : ℂ) * I + x)}).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 2 := by
  simp only [AutomorphicRepresentationsGL.weilInductionComplexReal, Multiset.singleton_bind, SymmetricPowerDeduction.RI.D]
  split_ifs <;> simp [SymmetricPowerDeduction.RI.dim]

theorem sign_cast (e : Bool) : (((if e then -1 else 1 : ℤ)) : ℂ) = (-1) ^ e.toNat := by
  cases e <;> simp

end ArtinGaloisProofs.DeterminantRankOneFamily
