import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.KummerFormAtLevel
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Reduction

namespace PadicSections
namespace G

open HE

theorem kummerKernelCharacterCriterion_holds : KummerKernelCharacterCriterion := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKO m x hx hx0 g hg
  exact forall_congr' fun b => forall_congr' fun hb =>
    kummer_at_level p l hp hl hpl ka K hK D hR io ch hKO m b hb x hx hx0 g hg

end G
end PadicSections
