import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.SameImage
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.RiemannRochSpace

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem constantsEquivGenus_of_constantsEquivPlaces (hPl : ConstantsEquivPlaces) : ConstantsEquivGenus :=
  constantsEquivGenus_of_dim_and_degree hPl riemannRochDimConstantsChange_holds divisorDegreeConstantsChange_holds

theorem genusConstantsChange_of_constantsEquivPlaces (hPl : ConstantsEquivPlaces) : GenusConstantsChange :=
  genusConstantsChange_of_dim_and_degree hPl isoOfSameRange_holds riemannRochDimConstantsChange_holds divisorDegreeConstantsChange_holds

end G
end PadicSections

end
