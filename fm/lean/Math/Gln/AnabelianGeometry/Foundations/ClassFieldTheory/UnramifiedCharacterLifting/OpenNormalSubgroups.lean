import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.TransportStatements

namespace PadicSections
namespace G

open HE

theorem openSubgroupContainsOpenNormal_holds : OpenSubgroupContainsOpenNormal := by
  intro E _ N' hN'
  classical
  have h1 : (N' : Set (GK E)) ∈ nhds (1 : GK E) := hN'.mem_nhds N'.one_mem
  obtain ⟨M, hMf, hMn, hsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal E (Cl E) _).1 h1
  refine ⟨M.fixingSubgroup, ⟨⟨fun n hn g => ?_⟩, ?_⟩, fun g hg => hsub hg⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
    intro y hy
    have hmap := (IntermediateField.normal_iff_forall_map_eq'.1 hMn) g⁻¹
    have hy' : g⁻¹ y ∈ M := by
      rw [← hmap]; exact ⟨y, hy, rfl⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hn _ hy']
    show g (g.symm y) = y
    exact g.apply_symm_apply y
  · let b := Module.finBasis E M
    refine ⟨Finset.univ.image (fun i => ((b i : M) : Cl E)), fun g hg => ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have hlin : (g.toLinearMap.comp (M.val.toLinearMap) : M →ₗ[E] Cl E) = M.val.toLinearMap := by
      apply b.ext
      intro i
      exact hg _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    intro y hy
    have := LinearMap.congr_fun hlin ⟨y, hy⟩
    exact this

end G
end PadicSections
