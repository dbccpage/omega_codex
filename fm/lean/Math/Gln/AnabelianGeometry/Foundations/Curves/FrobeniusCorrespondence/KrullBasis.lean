import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G

theorem openNormalSubgroupBasis_holds : OpenNormalSubgroupBasis := by
  intro E _ U hU
  rw [krullTopology_mem_nhds_one_iff_of_normal] at hU
  obtain ⟨F, hF, hN, hFU⟩ := hU
  refine ⟨F.fixingSubgroup, ⟨F.fixingSubgroup_isOpen, ?_⟩, ?_, hFU⟩
  · rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  · rw [← IntermediateField.restrictNormalHom_ker, Subgroup.index_ker]
    have : Finite (F ≃ₐ[E] F) := inferInstance
    exact Nat.card_pos

theorem partnerProfinitePowStable_holds : PartnerProfinitePowStable := HE.partnerProfinitePowStable_of_basis openNormalSubgroupBasis_holds

end G
end PadicSections

end
