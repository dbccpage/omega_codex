import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupFixedField₃

open IntermediateField

theorem exists_fixingSubgroup_eq_of_isOpen₂ {K : Type} [Field K] (H : Subgroup (HE.GK K)) (hH : IsOpen (H : Set (HE.GK K))) :
    ∃ M : IntermediateField K (HE.Cl K), FiniteDimensional K M ∧ M.fixingSubgroup = H := by
  obtain ⟨E, hEfd, hEn, hEH⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K)
    (H : Set (HE.GK K))).mp (hH.mem_nhds H.one_mem)
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := HE.Cl K) E
  let H' : Subgroup (E ≃ₐ[K] E) := H.map r
  let F0 : IntermediateField K E := fixedField H'
  have hF0 : FiniteDimensional K F0 :=
    FiniteDimensional.finiteDimensional_submodule F0.toSubalgebra.toSubmodule
  have hfd : FiniteDimensional K (F0.map E.val) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap F0 E.val).toLinearEquiv
  refine ⟨F0.map E.val, hfd, ?_⟩
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hσ
    have h1 : r σ ∈ F0.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      apply Subtype.ext
      rw [AlgEquiv.restrictNormalHom_apply]
      exact hσ _ ⟨y, hy, rfl⟩
    rw [fixingSubgroup_fixedField] at h1
    obtain ⟨h, hH, hh⟩ := Subgroup.mem_map.1 h1
    have h2 : h⁻¹ * σ ∈ E.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, hh,
        inv_mul_cancel]
    have := H.mul_mem hH (hEH h2)
    simpa using this
  · intro hσ x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have h1 : r σ ∈ H' := Subgroup.mem_map_of_mem r hσ
    have h2 := (mem_fixedField_iff H' y).1 hy (r σ) h1
    have := congrArg Subtype.val h2
    rw [AlgEquiv.restrictNormalHom_apply] at this
    exact this

end OpenSubgroupFixedField₃
end G
end PadicSections
