import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part02

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem s0d_of : ThetaFunctionFirstStatement → S0d := by
  intro _ p K k Ω _ _ _ _ _ _ _ _ _ h T _ L _ n A _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq]
    intro B _ _
    exact ThetaVarietyData.isRationalPeriodicFunction_congr T (ThetaVarietyData.isRationalPeriodicFunction_zero T L (T.ThetaTranslateProduct B)) (fun _ hX => hX)
      (fun X => by simp)
  · intro f f' hf hf'
    rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq] at hf hf' ⊢
    intro B hB hs
    exact ThetaVarietyData.isRationalPeriodicFunction_congr T (ThetaVarietyData.isRationalPeriodicFunction_add T (hf B hB hs) (hf' B hB hs)) (fun _ hX => hX)
      (fun X => by simp only [Pi.add_apply, add_div])
  · intro a ha f hf
    rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq] at hf ⊢
    intro B hB hs
    exact ThetaVarietyData.isRationalPeriodicFunction_congr T (ThetaVarietyData.isRationalPeriodicFunction_const_mul T a ha (hf B hB hs)) (fun _ hX => hX)
      (fun X => by simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc])

end PadicSections.G.ThetaVarieties
