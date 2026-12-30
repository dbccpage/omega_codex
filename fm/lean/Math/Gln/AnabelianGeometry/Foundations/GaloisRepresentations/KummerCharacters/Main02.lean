import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.KummerFormAtLevel
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelAtLevel

namespace PadicSections
namespace G

open HE

theorem kummerKerIffCharacterPow_holds : KummerKerIffCharacterPow := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKO m b hb x hx hx0 g hg
  exact kummer_at_level p l hp hl hpl ka K hK D hR io ch hKO m b hb x hx hx0 g hg

end G
end PadicSections
