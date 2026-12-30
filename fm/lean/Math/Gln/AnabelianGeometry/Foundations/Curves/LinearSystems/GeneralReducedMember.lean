import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMemberAssembly
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.InfiniteFields.AvoidingProperSubspaces
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.CoprimeSection
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.PencilLocalOrders

namespace PadicSections
namespace G

theorem generalReducedMember_holds (p : ℕ) : GeneralReducedMember p :=
  general_reduced_member_of_parts p finite_zeros_on_line_holds (exists_coprime_section_holds p) (pencil_general_member_reduced_holds p)

end G
end PadicSections
