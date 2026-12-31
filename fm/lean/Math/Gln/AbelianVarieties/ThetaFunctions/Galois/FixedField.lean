import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace Five.EventuallyIntegral

open Filter Height

theorem mem_of_fixed (k : Fld) {z : Qb} (h : ∀ g : Gal k, g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ Qb := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end Five.EventuallyIntegral
