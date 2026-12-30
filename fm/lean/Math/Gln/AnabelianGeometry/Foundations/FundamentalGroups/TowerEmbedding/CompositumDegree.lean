import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField Module

theorem finrank_adjoin_range_embedding_eq {L F AA E : Type} [Field L] [Field F] [Algebra L F] [Field AA] [Algebra F AA]
    [Algebra L AA] [IsScalarTower L F AA] [Field E] [Algebra L E] [FiniteDimensional L E]
    [Algebra.IsSeparable L E] (ιa : E →ₐ[L] AA)
    (hfd : FiniteDimensional F (adjoin F (Set.range ιa)))
    (hli : LinearIndependent F (fun i => ιa (Module.finBasis L E i))) :
    finrank F (adjoin F (Set.range ιa)) = finrank L E := by
  apply le_antisymm
  · obtain ⟨θ, hθ⟩ := Field.exists_primitive_element L E
    have hθi : IsIntegral L θ := IsIntegral.of_finite L θ
    have hιi : IsIntegral F (ιa θ) := ((hθi.map ιa).tower_top)
    have hle : adjoin F (Set.range ιa) ≤ F⟮ιa θ⟯ := by
      rw [adjoin_le_iff]
      rintro _ ⟨e, rfl⟩
      have he : e ∈ L⟮θ⟯ := by rw [hθ]; trivial
      have h1 : ιa e ∈ (L⟮θ⟯).map ιa := ⟨e, he, rfl⟩
      rw [adjoin_map, Set.image_singleton] at h1
      have h2 : L⟮ιa θ⟯ ≤ (F⟮ιa θ⟯).restrictScalars L :=
        adjoin_le_iff.2 (fun x hx => subset_adjoin F _ hx)
      exact h2 h1
    have hfd2 : FiniteDimensional F F⟮ιa θ⟯ := adjoin.finiteDimensional hιi
    have h1 := finrank_le_of_le_right (K := F) hle
    rw [adjoin.finrank hιi] at h1
    have hdvd : minpoly F (ιa θ) ∣ (minpoly L θ).map (algebraMap L F) := by
      apply minpoly.dvd
      rw [aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have h2 := natDegree_le_of_dvd hdvd ((minpoly.monic hθi).map _).ne_zero
    rw [(minpoly.monic hθi).natDegree_map] at h2
    have h3 : finrank L E = (minpoly L θ).natDegree := by
      rw [← adjoin.finrank hθi, hθ, finrank_top']
    omega
  · have hli' : LinearIndependent F (fun i => (⟨ιa (Module.finBasis L E i),
        subset_adjoin F _ ⟨_, rfl⟩⟩ : adjoin F (Set.range ιa))) :=
      LinearIndependent.of_comp (adjoin F (Set.range ιa)).val.toLinearMap hli
    have := hli'.fintype_card_le_finrank
    simpa using this

end G
end PadicSections
