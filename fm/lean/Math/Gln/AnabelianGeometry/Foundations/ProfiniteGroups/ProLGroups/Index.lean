import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FaithfulAction

namespace PadicSections
namespace G

theorem cgIdx_holds : PadicSections.G.OpenSubgroupFiniteIndex := by
  intro G _ _ _ _ H hH
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  exact Subgroup.index_ne_zero_of_finite

end G
end PadicSections
