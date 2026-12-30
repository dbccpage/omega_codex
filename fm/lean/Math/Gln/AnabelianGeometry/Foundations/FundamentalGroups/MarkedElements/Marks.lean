import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.Transport

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

open B
open Pointwise

theorem mem_closure_zpowers_symm_iff {D D' : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] (e : D ≃ₜ* D') (g : D') (h : D) :
    h ∈ (Subgroup.zpowers (e.symm g)).topologicalClosure ↔ e h ∈ (Subgroup.zpowers g).topologicalClosure := by
  constructor
  · intro hh
    have := map_mem_topologicalClosure_of_map_le e.toMulEquiv.toMonoidHom e.continuous _ (Subgroup.zpowers g) ?_ hh
    · exact this
    · rw [MonoidHom.map_zpowers, tr_s2, e.apply_symm_apply]
  · intro hh
    have := map_mem_topologicalClosure_of_map_le e.symm.toMulEquiv.toMonoidHom e.symm.continuous _ (Subgroup.zpowers (e.symm g)) ?_ hh
    · rwa [tr_s1, e.symm_apply_apply] at this
    · rw [MonoidHom.map_zpowers]; rfl

theorem mk_holds : MarkTransport := by
  intro l k _ n a E' _ _ _ F c' al hM i
  obtain ⟨W, hW, f, hf⟩ := hM i
  refine ⟨W, hW, al.symm f, ?_⟩
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_closure_zpowers_symm_iff al]
  have h1 : g ∈ twStab W ↔ al g ∈ (twStab W).map al.toMulEquiv.toMonoidHom := by
    constructor
    · intro hg; exact ⟨g, hg, rfl⟩
    · rintro ⟨g', hg', he⟩
      have : g' = g := al.injective he
      rwa [← this]
  rw [h1, hf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

end TypeZeroMarkedElements
end G
end PadicSections
