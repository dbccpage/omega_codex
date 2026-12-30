import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open B

def PlaceResidueFieldFinite : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunField ka K →
    ∀ V : HPlace ka K, FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)

end G
end PadicSections
