import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.UniformLevel
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
theorem c9_holds : C9 := by
  intro G _ _ _ _ _ N W A hW hA h
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  obtain ⟨U, hU⟩ := hA.isCompact.elim_directed_cover
    (fun U : OpenNormalSubgroup G => {g | ∃ h ∈ N, ∀ u ∈ U, h * g * u ∈ W}) (fun U => by
      rw [isOpen_iff_mem_nhds]
      rintro g ⟨h, hh, H⟩
      have : (fun x => g⁻¹ * x) ⁻¹' (U : Set G) ∈ nhds g :=
        (U.toOpenSubgroup.isOpen.preimage (by fun_prop)).mem_nhds (by simp)
      filter_upwards [this] with x hx
      refine ⟨h, hh, fun u hu => ?_⟩
      simpa [mul_assoc] using H _ (mul_mem hx hu)) (fun g hg => by
      obtain ⟨h, hh, H⟩ := h g hg
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (U := (fun x => h * g * x) ⁻¹' W) (hW.preimage (by fun_prop)) (by simpa using H)
      exact Set.mem_iUnion.2 ⟨U, h, hh, fun u hu => hU hu⟩) (fun U V =>
      ⟨U ⊓ V, fun g ⟨h, hh, H⟩ => ⟨h, hh, fun u hu => H u hu.1⟩,
        fun g ⟨h, hh, H⟩ => ⟨h, hh, fun u hu => H u hu.2⟩⟩)
  exact ⟨U, hU⟩
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
