import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.PushforwardOnClasses
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ValuesAtPushedPlace
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.CoefficientsFromBase
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem frobenius_lift_push_classes_of (hW1 : W1) (hN : N1) (hX1 : X1) (hM1 : M1) (hF : TiltClassFrobenius) : FrobeniusLiftPushClasses :=
  frobeniusLiftPushClasses_of_pushPlace hW1 hN (frobeniusLiftPushPlace_of_pushedPlaceValues pushed_place_values_holds (place_eq_of_disc_values_of hX1 hM1)) (coverFrobeniusOnPoints_of_tiltClassFrobenius hW1 hN hF)
end PadicSections.G.LocalCurveModels
