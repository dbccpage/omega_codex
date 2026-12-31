import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.GaloisCyclicFixedFieldStatement

noncomputable section

namespace PadicSections
namespace G

theorem cyclicFixedField_holds : Nf0DfGal := by
  intro K _ _ L _ _ _ _ τ
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hfix : IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (Subgroup.zpowers τ)) = Subgroup.zpowers τ :=
    IntermediateField.fixingSubgroup_fixedField _
  refine ⟨?_, ?_, ?_⟩
  · have e := ((IntermediateField.fixingSubgroupEquiv
      (IntermediateField.fixedField (Subgroup.zpowers τ))).symm.trans (MulEquiv.subgroupCongr hfix))
    exact e.isCyclic.2 inferInstance
  · rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
  · intro σ hσ
    rw [← hfix]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 hσ

end G
end PadicSections
