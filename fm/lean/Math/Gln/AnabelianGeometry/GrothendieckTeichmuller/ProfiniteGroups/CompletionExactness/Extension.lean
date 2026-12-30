import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem p1_ext : ProfiniteExtensionStatement := by
  intro G P _ _ _ _
  have : T2Space P := inferInstance
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · have hfg : (f : Hat G → P) = g :=
      (Hat.dense (G := G)).equalizer f.continuous g.continuous (funext h)
    ext x
    exact congrFun hfg x
  · have hc : Continuous (Hat.lift f) := (Hat.lift f).continuous
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ closure (Set.range (Hat.of : G → Hat G)) := by
        rw [(Hat.dense (G := G)).closure_range]; trivial
      have h1 : Hat.lift f x ∈ closure (Hat.lift f '' Set.range (Hat.of : G → Hat G)) :=
        map_mem_closure hc hx (fun y hy => Set.mem_image_of_mem _ hy)
      have h2 : Hat.lift f '' Set.range (Hat.of : G → Hat G) = Set.range f := by
        rw [← Set.range_comp]; congr 1; funext y; exact Hat.lift_of f y
      rw [h2] at h1
      unfold cl
      rw [Subgroup.topologicalClosure_coe]
      exact closure_mono (Subgroup.subset_closure) h1
    · have hcl : IsClosed (Set.range (Hat.lift f)) :=
        (isCompact_range hc).isClosed
      let R : Subgroup P := (Hat.lift f).toMonoidHom.range
      have hR : (R : Set P) = Set.range (Hat.lift f) := rfl
      have hsub : Subgroup.closure (Set.range f) ≤ R := by
        rw [Subgroup.closure_le]
        rintro _ ⟨y, rfl⟩
        exact ⟨Hat.of y, Hat.lift_of f y⟩
      have htop : (Subgroup.closure (Set.range f)).topologicalClosure ≤ R :=
        Subgroup.topologicalClosure_minimal _ hsub (by rw [hR]; exact hcl)
      intro z hz
      exact htop hz

end P1
end PadicSections.GrothendieckTeichmullerTheory
