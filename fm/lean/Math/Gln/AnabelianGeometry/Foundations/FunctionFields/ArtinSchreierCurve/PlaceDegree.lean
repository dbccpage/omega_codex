import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.LocalDisc.AffinoidCoordinates
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.FunctionField
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.PlaceAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.Regularity

namespace PadicSections
namespace H

theorem artinSchreierPlacesDegreeOne_holds : ArtinSchreierPlacesDegreeOne := by
  intro q _ k _ _ _ _ hq2 P
  exact K.RPlaceE_deg1 k (ArtinSchreierFunctionField q k) (artinSchreierFunctionField_isFunField q k hq2) P

theorem L4_Inf : ArtinSchreierUniquePole := by
  intro q hp k _ _ _ _ hq2
  have hq : 2 ≤ q := hp.out.two_le
  have hodd : Odd q := hp.out.odd_of_ne_two hq2
  obtain ⟨P, hP⟩ := exists_place_artinSchreierBaseCoord_notMem (k := k) hq
  exact ⟨P, hP, fun P' hP' => place_unique_of_artinSchreierBaseCoord_notMem hq hodd P' P hP' hP⟩

end H
end PadicSections
