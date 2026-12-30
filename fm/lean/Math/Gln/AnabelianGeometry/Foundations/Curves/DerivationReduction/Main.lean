import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.RegularLift
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.SecondHalf

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem stated_property_of_auxiliary (hAv : LocalEquationTermAdditivity) (hLeR : LocalEquationAuxiliaryC) (hR2 : R2) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8L) : DerivationReductionStep :=
  ar_of_averageOfRegularLift_integralGenericValues (averageOfRegularLift_of_additivity_leR_r2 hAv hLeR hR2) (integralGenericValues_of_xt_jr_j8L hXt hJR hJ8)

end PadicSections.G.Mv
