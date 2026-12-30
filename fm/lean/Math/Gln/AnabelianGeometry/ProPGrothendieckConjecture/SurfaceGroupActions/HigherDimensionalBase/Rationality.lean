import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.TensorWithValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.FiniteStableSet

namespace ProPGrothendieck.SurfaceActionLimitTower.M
theorem m_algebraicOfAlgebraicOnLines : SmallSetProperties → RationalPointProperties → RLD → SumsOverLinePoints → AlgebraicOfAlgebraicOnLines := fun a b c d => algebraicOfAlgebraicOnLines_of a b c d (cosetSeparatingElements_of_rationalPointProperties b)
end ProPGrothendieck.SurfaceActionLimitTower.M
