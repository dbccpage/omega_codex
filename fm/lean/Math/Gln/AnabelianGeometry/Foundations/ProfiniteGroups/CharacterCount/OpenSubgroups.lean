import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem CgLiftESub_compact [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    CompactSpace H :=
  isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact

theorem proL_of_isOpen_subgroup [CompactSpace G] {l : ℕ} (hl : l.Prime) (hP : CgProL l G)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) : CgProL l H := by
  intro N _ hN
  have hA : IsOpen ((N.map H.subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtype_val _ hN
  obtain ⟨M, hM⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨(N.map H.subtype).isClosed_of_isOpen hA, hA⟩ (N.map H.subtype).one_mem
  obtain ⟨a, ha⟩ := hP M.toSubgroup M.isNormal' M.isOpen'
  have hdvd : (N.map H.subtype).index ∣ M.toSubgroup.index := Subgroup.index_dvd_of_le hM
  rw [Subgroup.index_map_subtype, ha] at hdvd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl).1 (dvd_of_mul_right_dvd hdvd)
  exact ⟨k, hk⟩

end

end G
end PadicSections
