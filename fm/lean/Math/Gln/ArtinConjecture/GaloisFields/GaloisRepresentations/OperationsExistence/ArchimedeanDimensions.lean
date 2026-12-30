import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalParameterResInd
open ArtinGalois.Par

def realParameterDimension (P : RealParameter₄) : ℕ := (P.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum

theorem realDimension_tensor (P Q : RealParameter₄) : realParameterDimension (tensorReal P Q) = realParameterDimension P * realParameterDimension Q := WeilDeligneTheory.laws_real.dim_tensorParameter P Q
theorem dim_dual_real (P : RealParameter₄) : realParameterDimension (dualReal P) = realParameterDimension P := WeilDeligneTheory.laws_real.parameterDim_dualParameter P
theorem tensor_real_comm (P Q : RealParameter₄) : tensorReal P Q = tensorReal Q P := WeilDeligneTheory.laws_real.tensorComm₂ P Q
theorem dual_dual_real (P : RealParameter₄) : dualReal (dualReal P) = P := WeilDeligneTheory.laws_real.dualParameter_dualParameter P
theorem card_tensor_complex (P Q : ComplexParameter₅) : Multiset.card (tensorComplex P Q) = Multiset.card P * Multiset.card Q := by
  simp [tensorComplex, Multiset.card_bind]
theorem card_dual_complex (P : ComplexParameter₅) : Multiset.card (dualComplex P) = Multiset.card P := by simp [dualComplex]
theorem tensor_complex_comm (P Q : ComplexParameter₅) : tensorComplex P Q = tensorComplex Q P := by
  unfold tensorComplex
  rw [Multiset.bind_map_comm]
  simp [add_comm]
theorem dual_dual_complex (P : ComplexParameter₅) : dualComplex (dualComplex P) = P := by simp [dualComplex]
theorem dim_real_add (P Q : RealParameter₄) : realParameterDimension (P + Q) = realParameterDimension P + realParameterDimension Q := by simp [realParameterDimension]
theorem dim_real_sum {ι : Type} (s : Finset ι) (P : ι → RealParameter₄) : realParameterDimension (∑ i ∈ s, P i) = ∑ i ∈ s, realParameterDimension (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [realParameterDimension]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dim_real_add, ih]

theorem dim_D (k : ℕ) (t : ℝ) : ((SymmetricPowerDeduction.RI.D k t).map SymmetricPowerDeduction.RI.dim).sum = 2 := by
  unfold SymmetricPowerDeduction.RI.D
  split_ifs <;> simp [SymmetricPowerDeduction.RI.dim]

theorem dR_weilInductionComplexReal (P : ComplexParameter₅) : realParameterDimension (AutomorphicRepresentationsGL.weilInductionComplexReal P) = 2 * Multiset.card P := by
  induction P using Multiset.induction_on with
  | empty => simp [realParameterDimension, AutomorphicRepresentationsGL.weilInductionComplexReal]
  | cons a P ih =>
    simp only [realParameterDimension, AutomorphicRepresentationsGL.weilInductionComplexReal, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Multiset.card_cons,
      Multiset.map_map, Function.comp_def] at ih ⊢
    rw [ih, dim_D]; ring

theorem card_restrict_real_complex (P : RealParameter₄) : Multiset.card (AutomorphicRepresentationsGL.restrictRealParameterToComplex P) = realParameterDimension P := by
  induction P using Multiset.induction_on with
  | empty => simp [realParameterDimension, AutomorphicRepresentationsGL.restrictRealParameterToComplex]
  | cons a P ih =>
    obtain ⟨⟨b⟩ | ⟨b⟩, c⟩ := a <;>
    simp only [realParameterDimension, AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.cons_bind, Multiset.map_cons, Multiset.sum_cons, Multiset.card_add] at ih ⊢ <;>
    rw [ih] <;> simp [SymmetricPowerDeduction.RI.dim]

theorem card_orient {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : InfinitePlace F) (w : InfinitePlace K) (P : ComplexParameter₅) :
    Multiset.card (ArtinGalois.Aut.orient v w P) = Multiset.card P := by
  unfold ArtinGalois.Aut.orient; split_ifs <;> simp

theorem sum_mult {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : InfinitePlace F) :
    ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, w.1.mult = v.mult * Module.finrank F K := by
  rw [← InfinitePlace.sum_inertiaDeg_eq_finrank F K v, Finset.mul_sum]
  have hiff : ∀ w : InfinitePlace K, w ∈ v.placesOver K ↔ w.comap (algebraMap F K) = v := fun w =>
    ⟨fun h => (Subtype.ext (h : w.LiesOver v).comp_eq.symm : v = w.comap _).symm,
      fun h => ⟨(congrArg Subtype.val h)⟩⟩
  rw [Finset.sum_subtype (p := fun w : InfinitePlace K => w.comap (algebraMap F K) = v) _
    (fun w => by rw [Set.mem_toFinset, hiff])]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : w.1.LiesOver v := (hiff w.1).2 w.2
  rw [InfinitePlace.inertiaDeg_eq_finrank, InfinitePlace.mult_mul_finrank]

end ArtinGaloisProofs.LocalParameterResInd
