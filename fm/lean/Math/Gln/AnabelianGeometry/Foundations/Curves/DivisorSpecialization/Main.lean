import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.RationalDivisorDifference
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.PrincipalReduction

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pp_of_divisorDifferenceReducesPrincipal (hSrA : SrA) (hSrB : SrB) (hSrD : SrD) (hSrE : SrE) (hSrG : SrG) (hAu0 : CurveAutomorphismProperties)
    (hXt : PlaceDivisorEleventhStatement) (hRa : PlaceDivisorFifthStatement) (hChw : Chw) (hHz : RepartitionIdentity) (hred : DivisorDifferenceReducesPrincipal) : PP :=
  divisorSpecialization_of_forms_pairing hSrE (correspondenceForms_equivariance hSrA hSrB hSrD hSrG hAu0 hXt hRa)
    (correspondenceForms_characterPart hSrA hSrB hSrD hSrG hAu0 hRa) (correspondenceForms_pairing_of_reduction hSrA hSrB hSrD hRa hChw hHz hred)

end PadicSections.G.Mv
