import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.TorsionCardinalityLowerBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.FunctionsWithDivisibleOrders

namespace PadicSections
namespace K

theorem RC0Low_main : PicZeroPrimeTorsionLowerBound := by
  intro k F _ _ _ _ _ _ _ _ h hk p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hInd, hdiv⟩ := exists_independent_functions_dvd_ord p k F hk
  exact RC0LowC_card h p hp f hInd fun i w => hdiv i w

end K
end PadicSections
