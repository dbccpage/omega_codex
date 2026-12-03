import algebraic_geometry.divisor_class.chern.Line
import algebraic_geometry.divisor_class.chern.ComponentProjectiveSpan
import algebraic_geometry.betti.ProjectivePresentationCohomology
import algebraic_geometry.divisor_class.chern.Iso
import algebraic_geometry.divisor_class.chern.Component
import algebraic_geometry.divisor_class.chern.WindingComparison
import algebraic_geometry.divisor_class.chern.ConcreteResidue
import algebraic_geometry.divisor_class.chern.SupportModel
import algebraic_geometry.divisor_class.chern.SupportedDivisorSum
import algebraic_geometry.divisor_class.chern.intrinsic.DivisorModel
import algebraic_geometry.divisor_class.chern.ComponentThomComparison
import algebraic_geometry.divisor_class.chern.positive.WindingNormalization
import algebraic_geometry.divisor_class.chern.CircleEquatorOrientation
import algebraic_geometry.divisor_class.chern.NormalGeometricTrace
import algebraic_geometry.divisor_class.chern.OrientationCondition
import algebraic_geometry.divisor_class.chern.NormalizedComparison
import algebraic_geometry.divisor_class.chern.LocalProductCoefficientOne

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
