import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement

namespace PadicSections
namespace G

theorem cgSep_holds : PadicSections.G.OpenSubgroupsSeparateOne := by
  intro G _ _ _ _ _ g hg V hV
  obtain ⟨U, hUc, h1U, hgU⟩ := exists_isClopen_of_totally_separated (α := G) (Ne.symm hg)
  have hVc : IsClopen (V : Set G) := ⟨Subgroup.isClosed_of_isOpen V hV, hV⟩
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one
    (hUc.inter hVc) ⟨h1U, V.one_mem⟩
  refine ⟨H.toSubgroup, H.isOpen, fun x hx => (hH hx).2, fun hgH => hgU (hH hgH).1⟩

end G
end PadicSections
