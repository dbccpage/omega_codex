import Mathlib

namespace PadicSections
namespace G

theorem closure_normalClosure_singleton_eq_of_generator {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (de : G) (I : Subgroup G) (hde : de ∈ I) (hI : I = (Subgroup.zpowers de).topologicalClosure) :
    (Subgroup.normalClosure ({de} : Set G)).topologicalClosure =
      (Subgroup.normalClosure (I : Set G)).topologicalClosure := by
  apply le_antisymm
  · exact Subgroup.topologicalClosure_mono
      (Subgroup.normalClosure_mono (Set.singleton_subset_iff.2 hde))
  · refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_topologicalClosure _)
    have : (Subgroup.normalClosure ({de} : Set G)).topologicalClosure.Normal :=
      Subgroup.is_normal_topologicalClosure _
    refine Subgroup.normalClosure_le_normal ?_
    intro u hu
    have hu' : u ∈ (Subgroup.zpowers de).topologicalClosure := by rw [← hI]; exact hu
    exact Subgroup.topologicalClosure_mono
      (Subgroup.zpowers_le.2 (Subgroup.subset_normalClosure (Set.mem_singleton de))) hu'

end G
end PadicSections
