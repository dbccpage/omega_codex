import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupStatement

noncomputable section

namespace PadicSections
namespace G

theorem krullNhdsContainsCoset_holds : KrullNhdsContainsCoset := by
  intro E _ M hM g U hU hgU
  have hs : (fun h => g * h) ⁻¹' U ∈ nhds (1 : HE.GK E) :=
    (hU.preimage (continuous_const_mul g)).mem_nhds (by simpa using hgU)
  obtain ⟨E0, hE0, hsub⟩ := (krullTopology_mem_nhds_one_iff E (HE.Cl E) _).mp hs
  refine ⟨E0 ⊔ M, inferInstance, le_sup_right, fun h hh => ?_⟩
  exact hsub (IntermediateField.fixingSubgroup_antitone le_sup_left hh)

end G
end PadicSections

end
