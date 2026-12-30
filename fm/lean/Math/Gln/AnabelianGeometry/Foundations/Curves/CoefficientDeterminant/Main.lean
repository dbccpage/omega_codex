import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Rows
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.CoefficientMap
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DivisorIndependence

namespace PadicSections.G.ThetaVarieties

theorem j0_of (hCf : CurveWithFormSecondClause) : J0 :=
  j0_of_parts hCf Cv.determinantDataExist_holds Cv.determinantVanishingCriterion_holds Cv.determinantRatioIndependent_holds

end PadicSections.G.ThetaVarieties
