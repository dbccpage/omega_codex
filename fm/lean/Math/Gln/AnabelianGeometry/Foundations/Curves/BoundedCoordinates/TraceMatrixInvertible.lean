import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.TraceStatements
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.TraceMatrix
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.SeparatingElement

namespace PadicSections
namespace G

theorem GrdNineCCutTFin_holds : FiniteOverRationalSubfield := by
  intro k₁ L _ _ _ p z hS
  have := hS.2.2.2.2.2.2
  exact FixedPlaceAsymptotics.finiteDimensional_adjoin_of_isSeparable hS.2.2.2.2.1 z

theorem GrdNineCCutTDet_holds : TraceMatrixInvertible := by
  intro k₁ L _ _ _ p z hS _ d e hspan hind _
  have := hS.2.2.2.2.2.2
  exact GrdNineCCutTDet_main z d e hspan hind

end G
end PadicSections
