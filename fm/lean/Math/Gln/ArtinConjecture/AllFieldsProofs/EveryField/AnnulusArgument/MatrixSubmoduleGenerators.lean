import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation

theorem exists_small_gen {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] {n : ℕ}
    (N : Submodule O (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) :
    ∃ s : Finset (Matrix (Fin (n + 1)) (Fin (n + 1)) O), s.card ≤ (n + 1) ^ 2 ∧
      Submodule.span O (s : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) = N := by
  classical
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Matrix.stdBasis O (Fin (n + 1)) (Fin (n + 1))) N
  refine ⟨Finset.univ.image (fun i => (b i : Matrix (Fin (n + 1)) (Fin (n + 1)) O)), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    have h := b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
    have h2 := h.fintype_card_le_finrank
    simpa [Module.finrank_matrix, pow_two] using h2
  · have h := congrArg (Submodule.map N.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [← Set.range_comp] at h
    exact h

end ArtinAllFieldsProofs.CoefficientLiftEvaluation
