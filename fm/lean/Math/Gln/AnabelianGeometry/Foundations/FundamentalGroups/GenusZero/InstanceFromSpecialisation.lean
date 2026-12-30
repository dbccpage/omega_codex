import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspInertia.CanonicalCuspElements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Surjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.CuspGroupInvariance
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.Cofinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.InnerInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.DataAtGoodPlace

namespace PadicSections
namespace G

open GenusZeroSpecialisation

theorem genusZeroNumberFieldInstance_holds (hS : ExistsSpecialisationIsomorphism) : GenusZeroNumberFieldInstance :=
  genusZeroNumberFieldInstance_of
    { surj := galoisLiftsToTower_holds
      numberFieldCompatibility := exists_canonical_cusp_elements
      keeps := keeps_cusps_of_fixed
      good := exists_finite_good_off
      inn := genusZero_lemma1 hS exists_finite_good_off
      atU := goodPlaceFrobeniusData_of hS galoisLiftsToTower_holds }

end G
end PadicSections
