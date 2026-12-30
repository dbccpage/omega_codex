import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow

noncomputable section

namespace PadicSections
namespace G

open B

theorem cuspGroupCyclicModOpen_holds : CuspGroupCyclicModOpen := by
  intro k L A _ _ _ _ _ l n g hk hl hlk S hC H hHo _ W _
  haveI := hk
  have hb : twBase k L A l := ⟨hk, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hl hlk
  obtain ⟨⟨si, hsi, -⟩, hst⟩ := canonical_inertia_generators k L A l (Set.range S) hb z hz W
  refine ⟨si, ?_⟩
  rw [hst si hsi, ← Subgroup.zpowers_eq_closure]
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    apply Subgroup.topologicalClosure_minimal _ le_sup_left
    exact Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right hHo)
  · exact sup_le_sup_right (Subgroup.le_topologicalClosure _) _

end G
end PadicSections
