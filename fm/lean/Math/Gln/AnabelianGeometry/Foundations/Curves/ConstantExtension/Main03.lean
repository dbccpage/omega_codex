import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.JacobianData

namespace PadicSections.G.JacobianBaseChange

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem jacobianConstantExtension_of (hPv : PlaceDivisorSecondStatement) (hLD : PlaceDivisorFirstStatement) (hFl0 : CurveWithFormSixthStatement) : UpJ :=
  JacobianBaseChangeParts.jacobianConstantExtension_of_parts (ModelUnderBaseChange.modelStableUnderBaseChange_of hPv hLD) (JacobianDataUnderBaseChange.jacobianStableUnderBaseChange_of hPv hLD hFl0)
    PointsUnderBaseChange.linkPassesToConstantExtension_holds

end PadicSections.G.JacobianBaseChange
