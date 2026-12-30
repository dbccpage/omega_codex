import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open PadicSections.B

def DegreeEqPoleDivisorDegree : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L], IsFunField k L →
  ∀ (f : L) (D : HDiv k L), Transcendental k f → IsDivOf k L f D →
    (Module.finrank (IntermediateField.adjoin k {f}) L : ℤ) = D.support.sum (fun V => max (-(D V)) 0)

end G
end PadicSections
