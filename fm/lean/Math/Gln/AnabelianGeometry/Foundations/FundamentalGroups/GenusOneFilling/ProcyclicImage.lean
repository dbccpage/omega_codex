import Mathlib

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace MarkingDescentImage

theorem img {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E']
    (F : Subgroup E) (F' : Subgroup E') (hF : IsClosed (F : Set E)) (qF : F →* F')
    (hq : Continuous qF) (f c : F) :
    (MulAut.conj f • (Subgroup.zpowers c).topologicalClosure).map qF =
      MulAut.conj (qF f) • (Subgroup.zpowers (qF c)).topologicalClosure := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  have hZ : (Subgroup.zpowers c).topologicalClosure.map qF =
      (Subgroup.zpowers (qF c)).topologicalClosure := by
    apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap]
      apply Subgroup.topologicalClosure_minimal
      · rw [Subgroup.zpowers_le]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
      · exact (Subgroup.isClosed_topologicalClosure _).preimage hq
    · apply Subgroup.topologicalClosure_minimal
      · rw [Subgroup.zpowers_le]
        exact Subgroup.mem_map.2 ⟨c, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩
      · have hc : IsCompact (((Subgroup.zpowers c).topologicalClosure : Subgroup F) : Set F) :=
          (Subgroup.isClosed_topologicalClosure _).isCompact
        rw [Subgroup.coe_map]
        exact (hc.image hq).isClosed
  rw [← hZ]
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(MulAut.conj f)⁻¹ • y, hy, ?_⟩
    simp [MulAut.smul_def, MulAut.inv_def]
  · rintro ⟨y, hy, hxy⟩
    refine ⟨MulAut.conj f • y, ?_, ?_⟩
    · rw [inv_smul_smul]
      exact hy
    · rw [← smul_inv_smul (MulAut.conj (qF f)) x, ← hxy]
      simp [MulAut.smul_def, MulAut.conj_apply]

end MarkingDescentImage
end G
end PadicSections
