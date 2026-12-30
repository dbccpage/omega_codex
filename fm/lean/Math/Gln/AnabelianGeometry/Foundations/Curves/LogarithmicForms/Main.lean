import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.Statement
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FiniteExtensions
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

namespace PadicSections
namespace G

theorem blockH_holds : BlockH :=
  partnerPlaceProperties_of_inertiaTransfer (cN4Bridge_of_frob frobeniusExistsAtValuationRing_holds)

theorem hBlockFromN_holds : PadicSections.G.HBlockFromN := fun _ => blockH_holds

end G
end PadicSections
