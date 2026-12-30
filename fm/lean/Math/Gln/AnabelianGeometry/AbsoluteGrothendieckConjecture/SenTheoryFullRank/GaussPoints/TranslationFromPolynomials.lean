import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationExponentialSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationGroupRing

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Fin

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation
  AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Core AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Asm

theorem small_translation_norm_of_polynomial_invariance (h : polynomialTranslationInvariance) : AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt.smallTranslationPreservesNorm := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW
  obtain ⟨ρ0, hρ0, hP⟩ := h p Cp G S hW
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_lieCoords_on_small S hW
  have hom := componentDecomposition_lemma1 (p := p)
  set ρ := min ρ0 (expConvergenceRadius p / (2 * (Kb + 1))) with hρ
  have hρ1 : 0 < expConvergenceRadius p / (2 * (Kb + 1)) := div_pos hom (by linarith)
  have hρpos : 0 < ρ := lt_min hρ0 hρ1
  have hKρ : Kb * ρ < expConvergenceRadius p := by
    have h1 : Kb * ρ ≤ Kb * (expConvergenceRadius p / (2 * (Kb + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hKb0
    have h2 : Kb * (expConvergenceRadius p / (2 * (Kb + 1))) < expConvergenceRadius p := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  refine ⟨ρ, hρpos, fun n hTn δ δ' hδC hδ'C hδr hδ'r Y hY hYT s cf hs hcf => ?_⟩
  have hG : isNormPreservingTranslation S (closedGaussVariableField S) δ δ' := by
    refine good_translation_of_polynomial_translation hP hδC hδ'C (fun j => (hδr j).trans (min_le_left _ _))
      (fun l => (hδ'r l).trans (min_le_left _ _)) fun t ht => ⟨fun j => ?_, fun l => ?_⟩
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul ((hKb t ht).1 j) (hδr j) (norm_nonneg _) hKb0) hKρ
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul ((hKb t ht).2 l) (hδ'r l) (norm_nonneg _) hKb0) hKρ
  exact F2_good S hW (closedGaussVariableField_closed S) (C_le_C1 S) hTn hδC hδ'C hG hY hYT s cf hs
    hcf

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Fin
