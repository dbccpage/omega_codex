import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem isGalois_adjoin_range_embedding {L F AA E : Type} [Field L] [Field F] [Algebra L F] [Field AA] [Algebra F AA]
    [Algebra L AA] [IsScalarTower L F AA] [IsAlgClosed AA] [Field E] [Algebra L E]
    [FiniteDimensional L E] [IsGalois L E] (ιa : E →ₐ[L] AA) :
    FiniteDimensional F (adjoin F (Set.range ιa)) ∧ IsGalois F (adjoin F (Set.range ιa)) := by
  obtain ⟨T, hTs, hTsp⟩ := IsGalois.is_separable_splitting_field L E
  obtain ⟨hspl, htop⟩ := isSplittingField_iff_intermediateField.1 hTsp
  have hR : ιa '' T.rootSet E = T.rootSet AA := hspl.image_rootSet ιa
  let T' := T.map (algebraMap L F)
  have hR' : T'.rootSet AA = T.rootSet AA := by
    simp [Set.ext_iff, Polynomial.mem_rootSet', T', Polynomial.aeval_map_algebraMap]
  have hK : adjoin F (Set.range ιa) = adjoin F (T'.rootSet AA) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨e, rfl⟩
      have he : e ∈ adjoin L (T.rootSet E) := by rw [htop]; trivial
      have h1 : ιa e ∈ (adjoin L (T.rootSet E)).map ιa := ⟨e, he, rfl⟩
      rw [adjoin_map, hR, ← hR'] at h1
      have h2 : adjoin L (T'.rootSet AA) ≤ (adjoin F (T'.rootSet AA)).restrictScalars L :=
        adjoin_le_iff.2 (fun x hx => subset_adjoin F _ hx)
      exact h2 h1
    · rw [adjoin_le_iff, hR', ← hR]
      rintro _ ⟨e, -, rfl⟩
      exact subset_adjoin F _ ⟨e, rfl⟩
  have hsplA : (T'.map (algebraMap F AA)).Splits := IsAlgClosed.splits _
  have hIS := adjoin_rootSet_isSplittingField hsplA
  rw [hK]
  exact ⟨hIS.finiteDimensional _ T', IsGalois.of_separable_splitting_field (p := T')
    (hTs.map)⟩

end G
end PadicSections
