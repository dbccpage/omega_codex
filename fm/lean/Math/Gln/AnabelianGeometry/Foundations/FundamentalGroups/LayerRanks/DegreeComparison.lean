import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.RelativeDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.DegreeInExtension

noncomputable section
namespace PadicSections
namespace G
namespace IntermediateDegreeMultiplicativity
open UltralimitFunctionField

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem degree_mul_of_intermediateField_le {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    {Fs M : IntermediateField F E} (hle : Fs ≤ M) [FiniteDimensional F M] (y : E) (hy : y ∈ Fs) :

    SubfieldElementDegree K F E Fs y ≤ SubfieldElementDegree K F E M y ∧
    SubfieldElementDegree K F E M y ≤ Module.finrank F M * SubfieldElementDegree K F E Fs y := by
  letI aF : Algebra K Fs := ((algebraMap F Fs).comp (algebraMap K F)).toAlgebra
  letI aM : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  letI aFM : Algebra Fs M := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K Fs M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F Fs M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional Fs M := FiniteDimensional.right F Fs M
  haveI : FiniteDimensional F Fs := FiniteDimensional.left F Fs M
  have hM : y ∈ M := hle hy
  have ht := ElementDegreeFiniteExtension.fdeg_algebraMap_eq_finrank_mul (K := K) (E := Fs) (M := M) ⟨y, hy⟩
  have hxe : algebraMap Fs M ⟨y, hy⟩ = ⟨y, hM⟩ := rfl
  rw [hxe] at ht
  have h1 : 1 ≤ Module.finrank Fs M := Module.finrank_pos
  have h2 : Module.finrank Fs M ≤ Module.finrank F M := by
    rw [← Module.finrank_mul_finrank F Fs M]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  unfold SubfieldElementDegree
  rw [dif_pos hy, dif_pos hM]
  refine ⟨?_, ?_⟩
  · change functionDegree₂ K Fs ⟨y, hy⟩ ≤ functionDegree₂ K M ⟨y, hM⟩
    rw [ht]; exact Nat.le_mul_of_pos_left _ h1
  · change functionDegree₂ K M ⟨y, hM⟩ ≤ _ * functionDegree₂ K Fs ⟨y, hy⟩
    rw [ht]; exact Nat.mul_le_mul_right _ h2

end IntermediateDegreeMultiplicativity
end G
end PadicSections
