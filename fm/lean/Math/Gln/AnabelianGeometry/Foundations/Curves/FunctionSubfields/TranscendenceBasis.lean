import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open scoped IntermediateField.algebraAdjoinAdjoin

theorem isFunField_trdeg_eq_one {F K : Type} [Field F] [Field K] [Algebra F K] (hK : B.IsFunField F K) :
    Algebra.trdeg F K = 1 := by
  obtain ⟨x, hx, halg⟩ := hK.2.1
  have hi : AlgebraicIndependent F (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff).mpr hx
  have ha : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range fun _ : Unit => x)) K := by
    rw [Set.range_const]
    exact (IntermediateField.isAlgebraic_adjoin_iff_top).mp halg
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).mpr ha
  rw [← hb.cardinalMk_eq_trdeg]
  simp

theorem isAlgebraic_adjoin_of_transcendental₇ {F K : Type} [Field F] [Field K] [Algebra F K] (hK : B.IsFunField F K)
    {b : K} (hb : Transcendental F b) :
    Algebra.IsAlgebraic (IntermediateField.adjoin F {b}) K := by
  have hi : AlgebraicIndependent F (fun _ : Unit => b) :=
    (algebraicIndependent_unique_type_iff).mpr hb
  have hB := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [isFunField_trdeg_eq_one hK]; simp)
  have := hB.isAlgebraic_field
  rwa [Set.range_const] at this

theorem finiteDimensional_of_essFiniteType_of_isAlgebraic {M K : Type} [Field M] [Field K] [Algebra M K] [Algebra.EssFiniteType M K]
    [Algebra.IsAlgebraic M K] : FiniteDimensional M K := by
  obtain ⟨S, hS⟩ := IntermediateField.fg_top M K
  have : FiniteDimensional M (IntermediateField.adjoin M (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := M) x).isIntegral)
  rw [hS] at this
  exact (IntermediateField.topEquiv (F := M) (E := K)).toLinearEquiv.finiteDimensional

end G
end PadicSections
