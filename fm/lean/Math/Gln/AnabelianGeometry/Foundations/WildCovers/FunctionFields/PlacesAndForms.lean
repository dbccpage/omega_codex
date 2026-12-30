import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.CyclicCoverIndependence
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.SeparablePullback
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusIndependence
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.DiscreteOfBound
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.ValueGroupCosets
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition

namespace PadicSections
namespace Y
open PadicSections.B PadicSections.O PadicSections.Z PadicSections.K

theorem forall_placesDiscrete : ∀ q : ℕ, PadicSections.Z.PlacesDiscrete₂.{0} q := fun q =>
  placesDiscreteImplication_holds.{0} q (placeHasTranscendentalUnconditional_holds.{0} q) (finiteOverTranscendentalUnconditional_holds.{0} q)
    (valueCosetsBoundUnconditional_holds.{0} q) (discreteOfCosetBoundUnconditional_holds.{0} q)

theorem functionFieldPlaces_inPlace : ∀ q : ℕ, PadicSections.Z.OCaInPlace.{0} q := fun q =>
  OCaInPlaceLOf_pf.{0} q (forall_placesDiscrete q)

theorem forall_formPullbackInjCoprimeDeg : ∀ q : ℕ, PadicSections.Z.FormPullbackInjCoprimeDeg.{0} q := fun q =>
  formPullbackInjCoprimeDegImplication_holds.{0} q (separableOfCoprimeDegreeUnconditional_holds.{0} q) (formPullbackInjSeparableUnconditional_holds.{0} q)

theorem uniformizer_differential_ne_zero_universe_zero : ∀ q : ℕ, PadicSections.Z.DUniformizerNeZero.{0} q := fun q =>
  dUniformizerNeZeroImplication_holds.{0} q (frobenius_uniformizerPowersSpan_holds q) (frobeniusCoeffUniqueImplication_holds.{0} q (frobeniusTermOrderGe_holds q) (infiniteOrderEqZero_holds q))

theorem forall_cyclicCoverFormsIndepCoprime : ∀ q : ℕ, PadicSections.Z.CyclicCoverFormsIndepCoprime.{0} q := fun q =>
  cyclicCoverFormsIndepCoprimeImplication_holds.{0} q (functionFieldPlaces_inPlace q) (forall_formPullbackInjCoprimeDeg q)
    (formsSpannedByDUniformizerImplication_holds.{0} q (frobenius_uniformizerPowersSpan_holds q)) (uniformizer_differential_ne_zero_universe_zero q)

end Y
end PadicSections
