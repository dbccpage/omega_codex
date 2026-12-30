import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZeroDecomposition

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

theorem closedMeetsCosetsEqUniv_holds : ClosedMeetsCosetsEqUniv := by
  intro E Q _ _ _ _ _ _ _ _ _ _ π hπ hs H hH hker hN
  have : CompactSpace Q := hs.compactSpace hπ
  have hcl : IsClosed (π '' (H : Set E)) := (hH.isCompact.image hπ).isClosed
  have hall : ∀ q : Q, q ∈ π '' (H : Set E) := by
    intro q
    rw [← hcl.closure_eq, mem_closure_iff]
    intro U hU hqU
    have hU' : IsOpen ((fun x => q * x) ⁻¹' U) := hU.preimage (continuous_const.mul continuous_id)
    obtain ⟨N, hNU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU'
      (by simpa using hqU)
    obtain ⟨e, heH, he⟩ := hN N.toSubgroup N.isOpen inferInstance q
    refine ⟨π e, ?_, e, heH, rfl⟩
    have h2 := hNU he
    simpa using h2
  rw [eq_top_iff]
  intro x _
  obtain ⟨h, hh, hx⟩ := hall (π x)
  have hk : x * h⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hx, mul_inv_cancel]
  simpa using H.mul_mem (hker hk) hh

end FamCut
end G
end PadicSections
