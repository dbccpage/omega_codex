import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.FromParts
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.Values
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.OffBadPlaces
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem y1k_of_ab (hW1 : W1) (hN : N1) (hW2 : W2) (hX1 : X1) (hM1 : M1) (hAb : AbelForDiscDivisors) : Y1K :=
  y1k_of_d hW1 hN hW2 hX1 hM1 hAb (frobenius_quotient_value_one_of hX1) disc_point_not_over_bad_holds
end PadicSections.G.LocalCurveModels
