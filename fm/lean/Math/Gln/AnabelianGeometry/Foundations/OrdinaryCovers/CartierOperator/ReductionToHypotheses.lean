import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.SeriesUniqueness
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DecompositionUniqueness
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.Minimum
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DivisorProducts
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.IndexAndRelations
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.LogarithmicForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusIntegralDerivative
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusExactForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusUniformizerDifferential
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.SeriesAndLogarithmicForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.SeriesExistence
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.UniformizerSpan
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Existence
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.PullbackCommutes
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.NewPartDecomposition
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.CyclicCoverIndependence
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.Part04
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.NewPart
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.DlogTorsionIndependence
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.LogarithmicForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem cartier_properties_of_hypotheses (q : ℕ) (hP : OCaInPlace.{u} q) (hD : ValueZPowUniformizer.{u} q) (hF : FrobeniusUniformizerPowersSpan.{u} q)
    (hS : FormPullbackInjCoprimeDeg.{u} q) (hE : ExistsPrincipalDivisor.{u} q) :
    CartierOperatorExists₂.{u} q ∧ CartierOnExpansions.{u} q ∧ CartierCoefficientsSpan.{u} q ∧ DlogHolomorphic.{u} q ∧
      DlogIndependent.{u} q ∧ CartierInjectiveOnNewForms.{u} q ∧ CartierMapsBoundedPoles.{u} q ∧ CartierKeepsNewFormPart.{u} q ∧ RegularDlogOfCartierFixed.{u} q := by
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
  have hDP := dlogProdZPowUnconditional_holds.{u} q
  have hDPw := divisorOfQthRootUnconditional_holds.{u} q
  have hDPr := divisorProdZPowUnconditional_holds.{u} q
  have hFq := frobeniusFixedPrimeFieldUnconditional_holds.{u} q
  have hFM := boundedPoleFormsMulUnconditional_holds.{u} q
  have hPC := cartierCommPullbackImplication_holds.{u} q hP hF hS1 hCh
  have hPI := cyclicCoverFormsIndepCoprimeImplication_holds.{u} q hP hS hS1 hDt
  have hND := newFormPartDecompositionUnconditional_holds.{u} q
  have hCNG := cartierKeepsNewFormPartImplication_holds.{u} q hP hCD hCH hPC hPI hFM hND hFS
  have hLG := dlogOfCartierFixedImplication_holds.{u} q hP hF hDU hS1 hDt hCh
  have hLD := divisorOfRegularDlogImplication_holds.{u} q hD hE hDI hDt hVC hFS
  exact ⟨cartierExistsImplication_holds.{u} q hP hCD, cartierSeriesImplication_holds.{u} q hSE hSU hDt,
    cartierSpanImplication_holds.{u} q hCD hSE hFZ, dlogHolomorphicImplication_holds.{u} q hD hDI,
    dlogIndependentImplication_holds.{u} q hP hCD hCDl hFq hDP hDE hDPw hDPr, cartierNewFormsOfIndexPart_holds.{u} q hCNG, hCH, hCNG,
    regularDlogOfCartierFixedImplication_holds.{u} q hLG hLD⟩

end Z
end PadicSections
