import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzAssembly
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.PrimeDegreeStep
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.EqualCount
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.GenusExists

namespace PadicSections
namespace G

theorem hurwitz_of_match (hM : FixedPlacesMatchUniqueExtension) : HurwitzFixedPlacesOfElement :=
  hurwitzFixedPlacesOfElement_of_primeDegree_of_match hurwitzPrimeDegreeGalois_holds hM

theorem fixedPlacesCountEqOfGroupIso_of_match (hM : FixedPlacesMatchUniqueExtension) : FixedPlacesCountEqOfGroupIso :=
  fixedPlaceCountEq_of_hurwitzFixedPlacesOfElement (hurwitz_of_match hM) fixedField_hasGenus

end G
end PadicSections
