import AlgebraicGeometry.DivisorClass.Chern.Line
import AlgebraicGeometry.DivisorClass.Chern.ComponentProjectiveSpan
import AlgebraicGeometry.Betti.ProjectivePresentationCohomology
import AlgebraicGeometry.DivisorClass.Chern.Iso
import AlgebraicGeometry.DivisorClass.Chern.Component
import AlgebraicGeometry.DivisorClass.Chern.WindingComparison
import AlgebraicGeometry.DivisorClass.Chern.ConcreteResidue
import AlgebraicGeometry.DivisorClass.Chern.SupportModel
import AlgebraicGeometry.DivisorClass.Chern.SupportedDivisorSum
import AlgebraicGeometry.DivisorClass.Chern.Intrinsic.DivisorModel
import AlgebraicGeometry.DivisorClass.Chern.ComponentThomComparison
import AlgebraicGeometry.DivisorClass.Chern.Positive.WindingNormalization
import AlgebraicGeometry.DivisorClass.Chern.CircleEquatorOrientation
import AlgebraicGeometry.DivisorClass.Chern.NormalGeometricTrace
import AlgebraicGeometry.DivisorClass.Chern.OrientationCondition
import AlgebraicGeometry.DivisorClass.Chern.NormalizedComparison
import AlgebraicGeometry.DivisorClass.Chern.LocalProductCoefficientOne

/-! # Lefschetz -/

namespace OAI.AlgebraicGeometry.DivisorClass.Chern.Lefschetz

open _root_.CategoryTheory _root_.AlgebraicGeometry

/-- ChernClass: every rational degree-two Hodge class is a finite
 rational linear combination of algebraic first Chern classes. -/
theorem lefschetz_one_one
    (X : Foundations.Scheme.SmoothProjective.SmoothProjectivePresentation)
    (a : X.rationalCohomology 2)
    (ha : X.IsRationalHodgeClass 1 a) :
    a ∈ Submodule.span ℚ (Set.range (First.firstChernClassQ X)) := by
  exact ComponentProjectiveSpan.originalPresentation_lefschetz_one_one X a ha

end OAI.AlgebraicGeometry.DivisorClass.Chern.Lefschetz
