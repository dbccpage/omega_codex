import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.DecompositionLemmas

noncomputable section

namespace PadicSections
namespace G

theorem GrdOne2R4Conj_holds : DecompositionImageWellDefined := by
  intro _ _ _ _ _ _ _ _ k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ N _ W W' _ _ h
  exact GrdOne2R4ConjA.eq N W W' h

end G
end PadicSections
