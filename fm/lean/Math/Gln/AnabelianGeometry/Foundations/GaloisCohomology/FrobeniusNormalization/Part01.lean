import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.Reduction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.KummerFormAtLevel

noncomputable section

namespace PadicSections
namespace G

theorem kummerZeroKillsPrimePart_holds : KummerZeroKillsPrimePart := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m b hb x hx hx0 hKZ g hg
  exact (kummer_at_level p l hp hl hpl ka K hK D hR io ch hKo m b hb x hx hx0 g hg).1
    (hKZ g hg b hb)

end G
end PadicSections
