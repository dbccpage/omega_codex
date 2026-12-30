import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.FromReduction
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.SeparableFactorization
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Main

namespace PadicSections
namespace G

theorem rootCharacterSum_holds : PadicSections.G.RootC2 :=
  rootCharacterSum_of_factorization_of_reduction rc2Fac_holds rc2RedA2_holds

end G
end PadicSections
