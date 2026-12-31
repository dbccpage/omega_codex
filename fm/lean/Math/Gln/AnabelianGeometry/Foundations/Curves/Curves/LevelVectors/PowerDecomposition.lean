import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main

namespace PadicSections
namespace K
open PadicSections.B PadicSections.O PadicSections.Z

theorem frobenius_uniformizerPowersSpan_holds (q : ℕ) : FrobeniusUniformizerPowersSpan.{0} q :=
  frobeniusUniformizerPowersSpanImplication_holds.{0} q (frobeniusRankLeImplication_holds.{0} q (finiteOverTranscendentalUnconditional_holds.{0} q)) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} q)
    (uniformizerNotQthPowerUnconditional_holds.{0} q)

theorem valueZPowUniformizer_holds (q : ℕ) : ValueZPowUniformizer.{0} q :=
  valueZPowUniformizerImplication_holds.{0} q (placesDiscreteImplication_holds.{0} q (placeHasTranscendentalUnconditional_holds.{0} q) (finiteOverTranscendentalUnconditional_holds.{0} q)
    (valueCosetsBoundUnconditional_holds.{0} q) (discreteOfCosetBoundUnconditional_holds.{0} q))

theorem frobeniusTermOrderGe_holds (q : ℕ) : FrobeniusTermOrderGe.{0} q := frobeniusTermOrderGeImplication_holds.{0} q (valueZPowUniformizer_holds q)

theorem infiniteOrderEqZero_holds (q : ℕ) : InfiniteOrderEqZero.{0} q := infiniteOrderEqZeroImplication_holds.{0} q (valueZPowUniformizer_holds q)

end K
end PadicSections
