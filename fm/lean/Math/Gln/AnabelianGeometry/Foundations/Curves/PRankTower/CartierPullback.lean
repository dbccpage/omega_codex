import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.PullbackCommutes

universe u

namespace PadicSections
namespace G
open PadicSections.Z PadicSections.B PadicSections.O

theorem pullComm (q : ℕ) : CartierCommPullback.{u} q := by
  have hFA := finiteOverTranscendentalUnconditional_holds.{u} q
  have hF := frobeniusUniformizerPowersSpanImplication_holds.{u} q (frobeniusRankLeImplication_holds.{u} q hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{u} q)
    (uniformizerNotQthPowerUnconditional_holds.{u} q)
  have hDA := placesDiscreteImplication_holds.{u} q (placeHasTranscendentalUnconditional_holds.{u} q) hFA (valueCosetsBoundUnconditional_holds.{u} q)
    (discreteOfCosetBoundUnconditional_holds.{u} q)
  exact cartierCommPullbackImplication_holds.{u} q (OCaInPlaceLOf_pf.{u} q hDA) hF (formsSpannedByDUniformizerImplication_holds.{u} q hF)
    (cartierTopCoeffFormulaUnconditional_holds.{u} q)

end G
end PadicSections
