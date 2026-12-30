import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DegreeZeroStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def GeometricPullbackDegreeZero : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p l n : ℕ), SaVStd k F p l n →
    ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ (z : F →ₐ[k] K₁) (D : HDiv k F) (D' : HDiv k K₁), IsDivisorPullback z D D' → D.deg = 0 → D'.deg = 0

end G
end PadicSections

end
