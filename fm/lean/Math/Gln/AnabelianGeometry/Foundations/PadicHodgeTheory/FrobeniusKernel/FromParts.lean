import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.PointSumsProof
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.Existence
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ValuesAtPushedPlace
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.CoefficientsFromBase
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem y1k_of_d (hW1 : W1) (hN : N1) (hW2 : W2) (hX1 : X1) (hM1 : M1) (hAb : AbelForDiscDivisors) (hV : FrobeniusQuotientValueOne) (hOff : DiscPointNotOverBad) : Y1K :=
  y1k_of_sig hW1 hN hW2 (frobenius_on_kernel_galois_of hAb (exists_tilt_frobenius_lift_of hX1) (frobeniusLiftPushPlace_of_pushedPlaceValues pushed_place_values_holds (place_eq_of_disc_values_of hX1 hM1)) hV hOff)
end PadicSections.G.LocalCurveModels
