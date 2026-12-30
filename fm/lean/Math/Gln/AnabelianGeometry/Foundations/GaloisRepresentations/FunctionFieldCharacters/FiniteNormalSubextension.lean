import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.ExistenceStatements

namespace PadicSections
namespace G

open HE

theorem open_contains_fixing_finite_normal : ExistenceStatements.S2 := by
  intro K _ H N hN hNH
  have : Normal K (Cl K) := IsAlgClosure.normal K (AlgebraicClosure K)
  have hn : (N : Set (GK K)) ∈ nhds (1 : GK K) := hN.mem_nhds N.one_mem
  obtain ⟨L, hfd, hnorm, hsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (Cl K) _).mp hn
  have hker := L.restrictNormalHom_ker
  have : L.fixingSubgroup.FiniteIndex := by
    rw [← hker]; exact Subgroup.finiteIndex_ker _
  refine ⟨L.fixingSubgroup, fun x hx => hsub hx, L.fixingSubgroup_isOpen, ?_, ?_⟩
  · rw [← hker]; exact MonoidHom.normal_ker _
  · infer_instance

end G
end PadicSections
