import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelStatements

noncomputable section

open scoped IntermediateField.algebraAdjoinAdjoin

namespace PadicSections
namespace G

theorem algebraicIndependentCardBound_holds : AlgebraicIndependentCardBound := by
  intro F _ s hs r x hx
  classical
  have hsub : ∀ y ∈ Subfield.closure (s : Set F),
      y ∈ IntermediateField.adjoin (⊥ : Subfield F) (s : Set F) := by
    intro y hy
    have : Subfield.closure (s : Set F) ≤
        (IntermediateField.adjoin (⊥ : Subfield F) (s : Set F)).toSubfield := by
      rw [Subfield.closure_le]
      exact IntermediateField.subset_adjoin _ _
    exact this hy
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin (⊥ : Subfield F) (s : Set F)) F := by
    constructor
    intro y
    obtain ⟨P, hP, hPc, hPe⟩ := hs y
    have hl : P ∈ Polynomial.lifts
        (algebraMap (IntermediateField.adjoin (⊥ : Subfield F) (s : Set F)) F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨P.coeff n, hsub _ (hPc n)⟩, rfl⟩
    obtain ⟨P', hP'⟩ := (Polynomial.mem_lifts P).1 hl
    refine ⟨P', fun h0 => hP (by rw [← hP', h0, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP', hPe]
  have halg2 : Algebra.IsAlgebraic (Algebra.adjoin (⊥ : Subfield F) (s : Set F)) F :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 halg
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (⊥ : Subfield F) (s : Set F)
  have h2 := hx.cardinalMk_le_trdeg
  have h3 := h2.trans h1
  simp only [Cardinal.mk_fintype, Fintype.card_fin] at h3
  have h4 : r ≤ Fintype.card (s : Set F) := by exact_mod_cast h3
  simpa using h4

end G
end PadicSections
