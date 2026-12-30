import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.AtRationalPoint
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.OfGenus

noncomputable section

namespace PadicSections
namespace G

theorem kloostermanGoodReduction_of_degreeGenus (hGen : KloostermanCurveDegreeGenus) (hFib : KloostermanFibreExists)
    (hVal : RatFuncClosureValuationRings) : KloostermanGoodReduction :=
  kloostermanGoodReduction_of_goodModel (kloostermanGoodModel_of_degreeGenus hGen) hFib hVal

end G
end PadicSections
