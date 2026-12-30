import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace GaloisOpenNormalSubgroups

open HE Topology

variable {K : Type} [Field K]

theorem fix_normal (E : IntermediateField K (Cl K)) [Normal K E] :
    (E.fixingSubgroup : Subgroup (GK K)).Normal := by
  constructor
  intro h hh s
  rw [IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
  intro x hx
  have hmap := (IntermediateField.normal_iff_forall_map_eq' (F := K) (K := E)).mp ‹_› s⁻¹
  have hx' : (s⁻¹ : GK K) x ∈ E := by
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hh _ hx']
  show s (s.symm x) = x
  exact AlgEquiv.apply_symm_apply s x

theorem nhds_normal (U : Set (GK K)) (hU : U ∈ 𝓝 (1 : GK K)) (F0 : IntermediateField K (Cl K))
    [FiniteDimensional K F0] :
    ∃ N : Subgroup (GK K), IsOpen (N : Set (GK K)) ∧ N.Normal ∧ (N : Set (GK K)) ⊆ U ∧
      N ≤ F0.fixingSubgroup := by
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) U).mp hU
  let E' := IntermediateField.normalClosure K (E ⊔ F0 : IntermediateField K (Cl K)) (Cl K)
  have hle : (E ⊔ F0 : IntermediateField K (Cl K)) ≤ E' := IntermediateField.le_normalClosure _
  refine ⟨E'.fixingSubgroup, E'.fixingSubgroup_isOpen, fix_normal E', ?_, ?_⟩
  · exact le_trans (IntermediateField.fixingSubgroup_antitone (le_trans le_sup_left hle)) hEU
  · exact IntermediateField.fixingSubgroup_antitone (le_trans le_sup_right hle)

end GaloisOpenNormalSubgroups
end G
end PadicSections

end
