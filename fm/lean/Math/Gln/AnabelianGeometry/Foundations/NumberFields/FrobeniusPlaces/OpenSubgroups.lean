import Mathlib

namespace PadicSections
namespace G
namespace OpenSubgroupCore

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem finiteIndex_of_isOpen_subgroup₃ (H : Subgroup G) (h : IsOpen (H : Set G)) : H.FiniteIndex := by
  have := H.quotient_finite_of_isOpen h
  exact Subgroup.finiteIndex_of_finite_quotient

theorem isOpen_normalCore_of_isOpen₇ (H : Subgroup G) (h : IsOpen (H : Set G)) :
    IsOpen (H.normalCore : Set G) := by
  have := finiteIndex_of_isOpen_subgroup₃ H h
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H.normalCore_isClosed (H.isClosed_of_isOpen h))

theorem isOpen_map_subtype_of_isOpen (W : Subgroup G) (hW : IsOpen (W : Set G)) (W' : Subgroup W)
    (h : IsOpen (W' : Set W)) : IsOpen ((W'.map W.subtype : Subgroup G) : Set G) := by
  have := hW.isOpenMap_subtype_val _ h
  rw [Subgroup.coe_map]
  exact this

end OpenSubgroupCore
end G
end PadicSections
