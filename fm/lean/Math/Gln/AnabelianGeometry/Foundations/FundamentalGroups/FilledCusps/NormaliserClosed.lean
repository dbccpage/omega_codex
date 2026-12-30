import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.CuspNormaliser

noncomputable section
open Pointwise

namespace PadicSections.G.Kal

variable {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}

theorem isClosed_cuspGroupNormalizer [TopologicalSpace G] [T2Space G]
    (π : E →* G) (hπc : Continuous π) (c : Fin n → π.ker) (i : Fin n) :
    IsClosed (cuspGroupNormalizer π c i : Set E) := by
  have hF : IsClosed (π.ker : Set E) := by
    have : (π.ker : Set E) = π ⁻¹' {1} := by ext x; simp
    rw [this]; exact isClosed_singleton.preimage hπc
  have hZc : IsClosed (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) := by
    unfold GenusZeroNumberField.KernelMarkedClosure; exact Subgroup.isClosed_topologicalClosure _
  have hZ : IsClosed (Subtype.val '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) : Set E) :=
    hF.isClosedEmbedding_subtypeVal.isClosedMap _ hZc
  have key : ∀ (z : π.ker) (e : E), MulAut.conjNormal e z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i ↔
      e * (z : E) * e⁻¹ ∈ Subtype.val '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) := by
    intro z e
    constructor
    · intro h; exact ⟨_, h, coe_conjNormal_ker π e z⟩
    · rintro ⟨y, hy, hye⟩
      have : y = MulAut.conjNormal e z := Subtype.ext (hye.trans (coe_conjNormal_ker π e z).symm)
      rw [← this]; exact hy
  have hset : (cuspGroupNormalizer π c i : Set E) = ⋂ z ∈ (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker),
      ({e : E | e * (z : E) * e⁻¹ ∈ Subtype.val '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker)} ∩
        {e : E | e⁻¹ * (z : E) * e⁻¹⁻¹ ∈ Subtype.val '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker)}) := by
    ext e
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [mem_cuspGroupNormalizer_iff]
    exact forall₂_congr fun z _ => and_congr (key z e) (key z e⁻¹)
  rw [hset]
  refine isClosed_biInter fun z _ => IsClosed.inter ?_ ?_
  · exact hZ.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
  · exact hZ.preimage ((continuous_inv.mul continuous_const).mul continuous_inv.inv)

end PadicSections.G.Kal
