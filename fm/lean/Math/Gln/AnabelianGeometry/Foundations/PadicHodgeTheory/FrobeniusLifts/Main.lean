import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.FromParts
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.Pushforward
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.FromAbel
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.EffectiveProduct
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.SeriesLemma
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.OrdersToDivisibility

namespace PadicSections.G.LocalCurveModels

theorem LtL_Y1_Top_holds (hX1 : X1) (hW1 : W1) (hW2 : W2) (hN1 : N1) (hL3 : L3) (hM1 : M1)
    (hM2 : M2) (hM3 : M3) : Y1 :=
  have hLoc : LocalSeriesLemmaMu := local_series_lemma_mu_holds
  y1_of hX1 hW1 hN1 (frobenius_lift_push_classes_of hW1 hN1 hX1 hM1 (tilt_class_frobenius_holds hN1 hW2))
    (y1k_of_ab hW1 hN1 hW2 hX1 hM1
      (abel_for_disc_divisors_of_series hN1 hL3 hW1 (function_of_positive_relation_mu_holds hN1 hX1 hM2)
        (finite_part_positive_divisor_of_model hM2 hM3 hX1 (discSeriesAlgebra_of_local hLoc)) hLoc (vanishingOrderDivisibility_of_local hLoc)))

end PadicSections.G.LocalCurveModels
