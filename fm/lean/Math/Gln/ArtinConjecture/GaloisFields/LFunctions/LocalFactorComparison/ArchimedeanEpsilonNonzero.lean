import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.NonzeroEntireFunctions
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par

section gen
variable {l : SymmetricPowerDeduction.Loc}
lemma parameterTensor_singleton (P : l.Par) (q : l.Irr × ℝ) :
    SymmetricPowerDeduction.Loc.tenP P {q} = P.bind fun a => (l.ten a.1 q.1).map fun c => (c, a.2 + q.2) := by
  simp [SymmetricPowerDeduction.Loc.tenP]
lemma parameterLFactorInv_bind₂ {α : Type} (P : Multiset α) (f : α → l.Par) (s : ℂ) :
    SymmetricPowerDeduction.Loc.ParameterLFactorInv (P.bind f) s = (P.map fun a => SymmetricPowerDeduction.Loc.ParameterLFactorInv (f a) s).prod := by
  simp [SymmetricPowerDeduction.Loc.ParameterLFactorInv, Multiset.map_bind, Multiset.prod_bind]
lemma parameterEpsilon_bind {α : Type} (P : Multiset α) (f : α → l.Par) (s : ℂ) :
    SymmetricPowerDeduction.Loc.parameterEpsilon (P.bind f) s = (P.map fun a => SymmetricPowerDeduction.Loc.parameterEpsilon (f a) s).prod := by
  simp [SymmetricPowerDeduction.Loc.parameterEpsilon, Multiset.map_bind, Multiset.prod_bind]
lemma parameterDual_bind {α : Type} (P : Multiset α) (f : α → l.Par) :
    SymmetricPowerDeduction.Loc.dualP (P.bind f) = P.bind fun a => SymmetricPowerDeduction.Loc.dualP (f a) := by
  simp [SymmetricPowerDeduction.Loc.dualP, Multiset.map_bind]
end gen

lemma prod_real_inverseLFactor_tensor_shift (e : Bool) (t : ℝ) (r : SymmetricPowerDeduction.RI) (u : ℂ) :
    ((SymmetricPowerDeduction.RI.realWeilTensorDecomposition r (.inl (e, t))).map fun c => SymmetricPowerDeduction.RI.RealWeilLFactorInv c u).prod =
      ((SymmetricPowerDeduction.RI.realWeilTensorDecomposition r (.inl (e, 0))).map fun c => SymmetricPowerDeduction.RI.RealWeilLFactorInv c (u + t * I)).prod := by
  rcases r with ⟨b, t0⟩ | ⟨k, t0⟩ <;> simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, SymmetricPowerDeduction.RI.RealWeilLFactorInv] <;> ring_nf

lemma prod_real_inverseLFactor_dual_tensor_shift (e : Bool) (t : ℝ) (r : SymmetricPowerDeduction.RI) (u : ℂ) :
    ((SymmetricPowerDeduction.RI.realWeilTensorDecomposition r (.inl (e, t))).map fun c => SymmetricPowerDeduction.RI.RealWeilLFactorInv (SymmetricPowerDeduction.RI.dual c) u).prod =
      ((SymmetricPowerDeduction.RI.realWeilTensorDecomposition r (.inl (e, 0))).map fun c => SymmetricPowerDeduction.RI.RealWeilLFactorInv (SymmetricPowerDeduction.RI.dual c) (u - t * I)).prod := by
  rcases r with ⟨b, t0⟩ | ⟨k, t0⟩ <;> simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, SymmetricPowerDeduction.RI.RealWeilLFactorInv, SymmetricPowerDeduction.RI.dual] <;> ring_nf

lemma prod_real_epsilon_tensor_shift (e : Bool) (t : ℝ) (r : SymmetricPowerDeduction.RI) (u u' : ℂ) :
    ((SymmetricPowerDeduction.RI.realWeilTensorDecomposition r (.inl (e, t))).map fun c => WeilDeligneTheory.realEpsilon c u).prod =
      ((SymmetricPowerDeduction.RI.realWeilTensorDecomposition r (.inl (e, 0))).map fun c => WeilDeligneTheory.realEpsilon c u').prod := by
  rcases r with ⟨b, t0⟩ | ⟨k, t0⟩ <;> simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, WeilDeligneTheory.realEpsilon]

lemma invLFactorReal_shift (P : RealParameter₄) (e : Bool) (t : ℝ) (s : ℂ) :
    invLFactorReal (tensorReal P {(.inl (e, t), 0)}) s = invLFactorReal (tensorReal P {(.inl (e, 0), 0)}) (s + t * I) := by
  rw [invLFactorReal, invLFactorReal, tensorReal, tensorReal]
  erw [parameterTensor_singleton, parameterTensor_singleton, parameterLFactorInv_bind₂, parameterLFactorInv_bind₂]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [SymmetricPowerDeduction.Loc.ParameterLFactorInv, Multiset.map_map, Function.comp_def]
  have h1 := prod_real_inverseLFactor_tensor_shift e t a.1 (s + ((a.2 + 0 : ℝ) : ℂ))
  have h2 : s + t * I + ((a.2 + 0 : ℝ) : ℂ) = s + ((a.2 + 0 : ℝ) : ℂ) + t * I := by ring
  rw [h2]
  exact h1

lemma invLFactorReal_dual_shift (P : RealParameter₄) (e : Bool) (t : ℝ) (s : ℂ) :
    invLFactorReal (dualReal (tensorReal P {(.inl (e, t), 0)})) s = invLFactorReal (dualReal (tensorReal P {(.inl (e, 0), 0)})) (s - t * I) := by
  rw [invLFactorReal, invLFactorReal, dualReal, dualReal, tensorReal, tensorReal]
  erw [parameterTensor_singleton, parameterTensor_singleton, parameterDual_bind, parameterDual_bind, parameterLFactorInv_bind₂, parameterLFactorInv_bind₂]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [SymmetricPowerDeduction.Loc.ParameterLFactorInv, SymmetricPowerDeduction.Loc.dualP, Multiset.map_map, Function.comp_def]
  have h1 := prod_real_inverseLFactor_dual_tensor_shift e t a.1 (s + ((-(a.2 + 0) : ℝ) : ℂ))
  have h2 : s - t * I + ((-(a.2 + 0) : ℝ) : ℂ) = s + ((-(a.2 + 0) : ℝ) : ℂ) - t * I := by ring
  rw [h2]
  exact h1

lemma realEpsilon_tensor_shift (P : RealParameter₄) (e : Bool) (t : ℝ) :
    epsilonReal (tensorReal P {(.inl (e, t), 0)}) = epsilonReal (tensorReal P {(.inl (e, 0), 0)}) := by
  rw [epsilonReal, epsilonReal, tensorReal, tensorReal]
  erw [parameterTensor_singleton, parameterTensor_singleton, parameterEpsilon_bind, parameterEpsilon_bind]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [SymmetricPowerDeduction.Loc.parameterEpsilon, Multiset.map_map, Function.comp_def]
  exact prod_real_epsilon_tensor_shift e t a.1 _ _

lemma complexTensor_singleton₂ (P : ComplexParameter₅) (k : ℤ) (z : ℂ) : tensorComplex P {(k, z)} = P.map fun c => (c.1 + k, c.2 + z) := by
  simp [tensorComplex, Multiset.bind_singleton]

lemma invLFactorComplex_shift (P : ComplexParameter₅) (k : ℤ) (t : ℝ) (s : ℂ) :
    invLFactorComplex (tensorComplex P {(k, (t : ℂ) * I)}) s = invLFactorComplex (tensorComplex P {(k, 0)}) (s + t * I) := by
  rw [complexTensor_singleton₂, complexTensor_singleton₂]
  simp only [invLFactorComplex, Multiset.map_map, Function.comp_def, add_zero]
  congr 1
  refine Multiset.map_congr rfl fun c _ => ?_
  ring_nf

lemma invLFactorComplex_dual_shift (P : ComplexParameter₅) (k : ℤ) (t : ℝ) (s : ℂ) :
    invLFactorComplex (dualComplex (tensorComplex P {(k, (t : ℂ) * I)})) s = invLFactorComplex (dualComplex (tensorComplex P {(k, 0)})) (s - t * I) := by
  rw [complexTensor_singleton₂, complexTensor_singleton₂]
  simp only [invLFactorComplex, dualComplex, Multiset.map_map, Function.comp_def, add_zero]
  congr 1
  refine Multiset.map_congr rfl fun c _ => ?_
  ring_nf

lemma complexEpsilon_tensor_shift (P : ComplexParameter₅) (k : ℤ) (t : ℝ) : epsilonComplex (tensorComplex P {(k, (t : ℂ) * I)}) = epsilonComplex (tensorComplex P {(k, 0)}) := by
  rw [complexTensor_singleton₂, complexTensor_singleton₂]
  simp only [epsilonComplex, Multiset.map_map, Function.comp_def]

lemma realEpsilon_ne_zero (P : RealParameter₄) : epsilonReal P ≠ 0 := by
  show (P.map fun a => WeilDeligneTheory.realEpsilon a.1 (0 + a.2)).prod ≠ 0
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
  rcases a with ⟨⟨b, t0⟩ | ⟨k, t0⟩, x⟩ <;> simp [WeilDeligneTheory.realEpsilon] at ha

lemma complexEpsilon_ne_zero (P : ComplexParameter₅) : epsilonComplex P ≠ 0 := by
  rw [epsilonComplex]
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
  exact pow_ne_zero _ I_ne_zero ha

end ArtinGaloisProofs.LocalFactorComparisonTwist
