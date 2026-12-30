import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements

universe u

namespace PadicSections
namespace G
namespace K



theorem transcendentalMapPreserved_holds : PadicSections.G.Z.TranscendentalMapPreserved.{u} := by
  intro K F F' _ _ _ _ _ _ _ x hx
  exact (transcendental_algebraMap_iff (algebraMap F F').injective).2 hx

end K
end G
end PadicSections
