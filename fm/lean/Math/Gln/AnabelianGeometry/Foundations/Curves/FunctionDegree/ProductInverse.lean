import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem functionDegree_eq_zero_of_isAlgebraic₂ (hF : B.IsFunField K F) {f : F} (hf : IsAlgebraic K f) : functionDegree₂ K F f = 0 := by
  unfold functionDegree₂
  apply Module.finrank_of_not_finite
  intro hfin
  obtain ⟨x, hx, -⟩ := hF.2.1
  haveI : FiniteDimensional K (IntermediateField.adjoin K {f}) :=
    IntermediateField.adjoin.finiteDimensional hf.isIntegral
  haveI : FiniteDimensional K F := Module.Finite.trans (IntermediateField.adjoin K {f}) F
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

theorem adjoin_algebraMap_add (c : K) (b : F) :
    IntermediateField.adjoin K {algebraMap K F c + b} = IntermediateField.adjoin K {b} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact add_mem (IntermediateField.algebraMap_mem _ c) (IntermediateField.mem_adjoin_simple_self K b)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h1 := IntermediateField.mem_adjoin_simple_self K (algebraMap K F c + b)
    have h2 : algebraMap K F c ∈ IntermediateField.adjoin K {algebraMap K F c + b} :=
      IntermediateField.algebraMap_mem _ c
    have := sub_mem h1 h2
    simpa using this

theorem adjoin_algebraMap_mul (c : K) (hc : c ≠ 0) (b : F) :
    IntermediateField.adjoin K {algebraMap K F c * b} = IntermediateField.adjoin K {b} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) (IntermediateField.mem_adjoin_simple_self K b)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h1 := IntermediateField.mem_adjoin_simple_self K (algebraMap K F c * b)
    have h2 : algebraMap K F c⁻¹ ∈ IntermediateField.adjoin K {algebraMap K F c * b} :=
      IntermediateField.algebraMap_mem _ _
    have := mul_mem h2 h1
    have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
    rwa [map_inv₀, ← mul_assoc, inv_mul_cancel₀ hc', one_mul] at this

theorem adjoin_simple_inv₂ (f : F) :
    IntermediateField.adjoin K {f⁻¹} = IntermediateField.adjoin K {f} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self K f)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self K f⁻¹)
    simpa using this

theorem fdeg_algebraMap_add (c : K) (b : F) : functionDegree₂ K F (algebraMap K F c + b) = functionDegree₂ K F b := by
  unfold functionDegree₂; rw [adjoin_algebraMap_add]

theorem fdeg_algebraMap_mul (c : K) (hc : c ≠ 0) (b : F) : functionDegree₂ K F (algebraMap K F c * b) = functionDegree₂ K F b := by
  unfold functionDegree₂; rw [adjoin_algebraMap_mul c hc]

theorem fdeg_inv (f : F) : functionDegree₂ K F f⁻¹ = functionDegree₂ K F f := by
  unfold functionDegree₂; rw [adjoin_simple_inv₂]

end UltralimitFunctionField
end G
end PadicSections
