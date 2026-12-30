import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusIndependence
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.DiscreteOfBound
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.ValueGroupCosets
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin

namespace PadicSections
namespace Y

theorem L0In_OCaInPlace (q : ℕ) : PadicSections.Z.OCaInPlace.{0} q :=
  PadicSections.Z.OCaInPlaceLOf_pf q (PadicSections.Z.placesDiscreteImplication_holds q (PadicSections.Z.placeHasTranscendentalUnconditional_holds q) (PadicSections.Z.finiteOverTranscendentalUnconditional_holds q)
    (PadicSections.Z.valueCosetsBoundUnconditional_holds q) (PadicSections.Z.discreteOfCosetBoundUnconditional_holds q))

end Y
end PadicSections
