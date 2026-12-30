import Gln.Functoriality.Statements.CentreFiniteness.PlaceCharacters
open NumberField Matrix MvPolynomial
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation P
theorem placeCentreFiniteness_holds : PlaceCentreFiniteness := by
  intro h0 F _ _ n L hL
  refine ⟨TT F, inferInstance, chi, EmbeddingOperator L, split, L_expand L, ?_, ?_⟩
  · intro w
    by_cases r : w.IsReal
    · refine ⟨fun e => ?_, fun e _ => (no_real_complex (ringEquivRealOfIsReal r) e).elim⟩
      rw [real_unique e (ringEquivRealOfIsReal r)]
      exact ⟨.inl ⟨w, r⟩, fun a b f => embeddingOperator_realPlace h0 hL ⟨w, r⟩ a b f⟩
    · have c := not_isReal_iff_isComplex.1 r
      refine ⟨fun e => (no_real_complex e (ringEquivComplexOfIsComplex c)).elim, fun e ce => ?_⟩
      rcases conj_cases (F := F) ⟨w, c⟩ e ce with t | t
      · rw [t]
        exact ⟨.inr (.inl ⟨w, c⟩), fun a b f => embeddingOperator_complex_place h0 hL ⟨w, c⟩ a b f⟩
      · rw [t]
        exact ⟨.inr (.inr ⟨w, c⟩), fun a b f => embeddingOperator_conj_complexPlace h0 hL ⟨w, c⟩ a b f⟩
  · intro τ Q hQ
    rcases τ with w | w | w
    · exact ⟨ℝ, inferInstance, _, (hQ w.1).1 (ringEquivRealOfIsReal w.2), fun a b f => embeddingOperator_realPlace h0 hL w a b f⟩
    · exact ⟨ℂ, inferInstance, _, (hQ w.1).2 (ringEquivComplexOfIsComplex w.2) (cC w), fun a b f => embeddingOperator_complex_place h0 hL w a b f⟩
    · exact ⟨ℂ, inferInstance, _, (hQ w.1).2 ((ringEquivComplexOfIsComplex w.2).trans starRingAut)
        (continuous_star.comp (cC w)), fun a b f => embeddingOperator_conj_complexPlace h0 hL w a b f⟩
end AutomorphicRepComparison.Z
