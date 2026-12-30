import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.ReductionToHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlaceExistence

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

theorem VDetBase_min (q : ℕ) : FrobeniusTermOrderGe.{0} q := frobeniusTermOrderGeImplication_holds.{0} q (PadicSections.K.valueZPowUniformizer_holds q)
theorem VDetBase_zero (q : ℕ) : InfiniteOrderEqZero.{0} q := infiniteOrderEqZeroImplication_holds.{0} q (PadicSections.K.valueZPowUniformizer_holds q)
theorem VDetBase_decUniq (q : ℕ) : FrobeniusCoeffUnique.{0} q :=
  frobeniusCoeffUniqueImplication_holds.{0} q (VDetBase_min q) (VDetBase_zero q)
theorem formsSpannedByDUniformizer_univ_zero (q : ℕ) : FormsSpannedByDUniformizer.{0} q := formsSpannedByDUniformizerImplication_holds.{0} q (PadicSections.K.frobenius_uniformizerPowersSpan_holds q)
theorem dUniformizerNeZero_univ_zero (q : ℕ) : DUniformizerNeZero.{0} q :=
  dUniformizerNeZeroImplication_holds.{0} q (PadicSections.K.frobenius_uniformizerPowersSpan_holds q) (VDetBase_decUniq q)
theorem cartierTopCoeffFormula_univ_zero (q : ℕ) : CartierTopCoeffFormula.{0} q := cartierTopCoeffFormulaUnconditional_holds.{0} q
theorem cartierExistsOfUniformizer_univ_zero (q : ℕ) : CartierExistsOfUniformizer.{0} q :=
  cartierExistsOfUniformizerImplication_holds.{0} q (PadicSections.K.frobenius_uniformizerPowersSpan_holds q) (VDetBase_decUniq q) (formsSpannedByDUniformizer_univ_zero q)
    (dUniformizerNeZero_univ_zero q) (cartierTopCoeffFormula_univ_zero q)
theorem cartierDividesOrder_univ_zero (q : ℕ) : CartierDividesOrder.{0} q :=
  cartierDividesOrderImplication_holds.{0} q (PadicSections.K.frobenius_uniformizerPowersSpan_holds q) (PadicSections.K.valueZPowUniformizer_holds q) (VDetBase_min q)
    (cartierTopCoeffFormula_univ_zero q)
theorem VDetBase_formInSpan (q : ℕ) : BoundedPoleFormsSpanEq.{0} q := boundedPoleFormsSpanEqUnconditional_holds.{0} q
theorem cartierMapsBoundedPoles_univ_zero (q : ℕ) : CartierMapsBoundedPoles.{0} q :=
  cartierMapsBoundedPolesImplication_holds.{0} q (cartierDividesOrder_univ_zero q) (VDetBase_formInSpan q)
theorem VDetBase_derivInt (q : ℕ) : DerivIntegralOfIntegral.{0} q :=
  derivIntegralOfIntegralImplication_holds.{0} q (PadicSections.K.frobenius_uniformizerPowersSpan_holds q) (PadicSections.K.valueZPowUniformizer_holds q) (VDetBase_min q)
theorem cartierOperatorExists_univ_zero (q : ℕ) : CartierOperatorExists₂.{0} q :=
  cartierExistsImplication_holds.{0} q (PadicSections.Y.L0In_OCaInPlace q) (cartierExistsOfUniformizer_univ_zero q)

end G
end PadicSections
