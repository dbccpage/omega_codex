import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.Existence
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem y1_of (hX1 : X1) (hW1 : W1) (hN1 : N1) (hPu : FrobeniusLiftPushClasses) (hK : Y1K) : Y1 :=
  y1_of_parts hW1 hN1 (y1s_of_parts (exists_tilt_frobenius_lift_of hX1) hPu) hK
end PadicSections.G.LocalCurveModels
