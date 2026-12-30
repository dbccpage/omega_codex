import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.Restriction

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem restrictNormalOfLE_cont {E E' : IntermediateField L A} (h : E ≤ E') [Normal L E] :
    Continuous (restrictNormalOfLE h) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨L', hL', hO⟩ := hN
  have := hL'
  obtain ⟨L'', hL''⟩ : ∃ L'' : IntermediateField L E',
    L'' = IntermediateField.map (IntermediateField.inclusion h) L' := ⟨_, rfl⟩
  have hfd : FiniteDimensional L L'' := by
    subst hL''
    exact Module.Finite.equiv (IntermediateField.equivMap L' (IntermediateField.inclusion h)).toLinearEquiv
  apply mem_nhds_iff.mpr
  refine ⟨L''.fixingSubgroup, ?_, IntermediateField.fixingSubgroup_isOpen L'',
    L''.fixingSubgroup.one_mem⟩
  intro x hx
  apply hO
  have hx' : ∀ z ∈ L'', x z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
  apply Subtype.ext
  rw [restrictNormalOfLE_spec h x y]
  have hm : IntermediateField.inclusion h y ∈ L'' := by
    rw [hL'']; exact ⟨y, hy, rfl⟩
  rw [hx' _ hm]
  rfl

end G
end PadicSections

end
