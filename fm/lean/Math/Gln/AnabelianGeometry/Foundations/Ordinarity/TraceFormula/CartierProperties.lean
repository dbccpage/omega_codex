import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.Z

theorem cartierFacts_holds (q : ℕ) : CartierFacts.{u} q := by
  have hFA := finiteOverTranscendentalUnconditional_holds.{u} q
  have hF := frobeniusUniformizerPowersSpanImplication_holds.{u} q (frobeniusRankLeImplication_holds.{u} q hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{u} q)
    (uniformizerNotQthPowerUnconditional_holds.{u} q)
  have hDA := placesDiscreteImplication_holds.{u} q (placeHasTranscendentalUnconditional_holds.{u} q) hFA (valueCosetsBoundUnconditional_holds.{u} q)
    (discreteOfCosetBoundUnconditional_holds.{u} q)
  have hP := OCaInPlaceLOf_pf.{u} q hDA
  have hD := valueZPowUniformizerImplication_holds.{u} q hDA
  have hVC := constantValueOneUnconditional_holds.{u} q
  have hZ := infiniteOrderEqZeroImplication_holds.{u} q hD
  have hM := frobeniusTermOrderGeImplication_holds.{u} q hD
  have hDU := frobeniusCoeffUniqueImplication_holds.{u} q hM hZ
  have hS1 := formsSpannedByDUniformizerImplication_holds.{u} q hF
  have hDt := dUniformizerNeZeroImplication_holds.{u} q hF hDU
  have hCh := cartierTopCoeffFormulaUnconditional_holds.{u} q
  have hCD := cartierExistsOfUniformizerImplication_holds.{u} q hF hDU hS1 hDt hCh
  have hCO := cartierDividesOrderImplication_holds.{u} q hF hD hM hCh
  have hFS := boundedPoleFormsSpanEqUnconditional_holds.{u} q
  have hCH := cartierMapsBoundedPolesImplication_holds.{u} q hCO hFS
  have hDI := derivIntegralOfIntegralImplication_holds.{u} q hF hD hM
  have hSU := localExpansionUniqueImplication_holds.{u} q hVC
  have hFZ := formEqZeroOfCoeffsImplication_holds.{u} q hZ
  have hSE := cartierExpansionExistsImplication_holds.{u} q hF hD hM hCh
  have hDE := qthPowerOfDEqZeroImplication_holds.{u} q hF hDU hDt hS1
  have hCDl := cartierFixesDlogUnconditional_holds.{u} q
  have hDPr := divisorProdZPowUnconditional_holds.{u} q
  have hFM := boundedPoleFormsMulUnconditional_holds.{u} q
  exact ⟨hCH, hFS, hCO, hCh, hS1, hF, hD, hVC, hSE, hFZ, hSU, hFM, hDPr, hZ, hM, hDU, hDt, hP,
    hCDl, hDE, hDI, hCD⟩

end O
end PadicSections
