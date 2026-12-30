import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem valuation_unif_zpow_le_of_le₃ {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
    (ht : IsUnif V t) {m n : ℤ} (h : m ≤ n) : V.1.valuation t ^ n ≤ V.1.valuation t ^ m :=
  (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).2 h

theorem levelsAntitone_holds : LevelsAntitone := by
  intro k F _ _ _ C S D hS j
  have key : ∀ V : HPlace k F, -(-(D + ((j : ℤ)) • S)) V ≤ -(-(D + (((j + 1 : ℕ) : ℤ)) • S)) V := by
    intro V
    have := hS V
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    push_cast
    nlinarith
  apply sup_le_sup
  · apply Submodule.span_mono
    intro f hf V t hV ht
    exact (hf V t hV ht).trans (valuation_unif_zpow_le_of_le₃ ht (key V))
  · apply Submodule.span_mono
    intro f hf V t hV ht
    exact (hf V t hV ht).trans (valuation_unif_zpow_le_of_le₃ ht (key V))

end G
end PadicSections
