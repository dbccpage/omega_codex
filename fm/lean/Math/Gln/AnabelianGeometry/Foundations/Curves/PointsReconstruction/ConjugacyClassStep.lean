import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZeroDecomposition

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open scoped Pointwise

private lemma isClosed_normalizer_of_isClosed₄ {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (Y : Subgroup E) (hY : IsClosed (Y : Set E)) :
    IsClosed ((Subgroup.normalizer (Y : Set E) : Subgroup E) : Set E) := by
  have hs : ((Subgroup.normalizer (Y : Set E) : Subgroup E) : Set E) =
      (⋂ h ∈ (Y : Set E), (fun g => g * h * g⁻¹) ⁻¹' (Y : Set E)) ∩
      (⋂ h ∈ (Y : Set E), (fun g => g⁻¹ * h * g) ⁻¹' (Y : Set E)) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hg
      exact ⟨fun h hh => (Subgroup.mem_normalizer_iff.mp hg h).mp hh,
        fun h hh => (Subgroup.mem_normalizer_iff''.mp hg h).mp hh⟩
    · rintro ⟨h1, h2⟩
      refine Subgroup.mem_normalizer_iff.mpr fun h => ⟨h1 h, fun hh => ?_⟩
      have := h2 _ hh
      simpa [mul_assoc] using this
  rw [hs]
  refine IsClosed.inter (isClosed_biInter fun h _ => hY.preimage ?_)
    (isClosed_biInter fun h _ => hY.preimage ?_) <;> fun_prop

private lemma conj_smul_eq_iff_mem_normalizer {E : Type} [Group E] (Y : Subgroup E) (g : E) :
    MulAut.conj g • Y = Y ↔ g ∈ Subgroup.normalizer (Y : Set E) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  rfl

theorem kernelConjClassStabilizer_holds : KernelConjClassStabilizer := by
  intro E Q _ _ _ _ _ _ _ _ _ π hπ Z hZ
  have hK : IsClosed (π.ker : Set E) := by
    have : (π.ker : Set E) = π ⁻¹' {1} := by ext; simp [MonoidHom.mem_ker]
    rw [this]; exact isClosed_singleton.preimage hπ
  have hY : IsClosed ((Z.map π.ker.subtype : Subgroup E) : Set E) := by
    have : ((Z.map π.ker.subtype : Subgroup E) : Set E) =
        (Subtype.val : π.ker → E) '' (Z : Set π.ker) := by
      ext; simp
    rw [this]; exact hK.isClosedEmbedding_subtypeVal.isClosedMap _ hZ
  refine ⟨π.ker ⊔ Subgroup.normalizer ((Z.map π.ker.subtype : Subgroup E) : Set E), ?_,
    le_sup_left, ?_⟩
  · rw [Subgroup.normal_mul]
    exact (hK.isCompact.mul (isClosed_normalizer_of_isClosed₄ _ hY).isCompact).isClosed
  · intro e
    rw [← SetLike.mem_coe, Subgroup.normal_mul]
    constructor
    · rintro ⟨f, hf, n, hn, rfl⟩
      refine ⟨f, hf, ?_⟩
      rw [map_mul, mul_smul, (conj_smul_eq_iff_mem_normalizer _ n).mpr hn]
    · rintro ⟨f, hf, h⟩
      refine ⟨f, hf, f⁻¹ * e, ?_, by group⟩
      rw [SetLike.mem_coe, ← conj_smul_eq_iff_mem_normalizer, map_mul, mul_smul, h, ← mul_smul, ← map_mul, inv_mul_cancel,
        map_one, one_smul]

end FamCut
end G
end PadicSections
