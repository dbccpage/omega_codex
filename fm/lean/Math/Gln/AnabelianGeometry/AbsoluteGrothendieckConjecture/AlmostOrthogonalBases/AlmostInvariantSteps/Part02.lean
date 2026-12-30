import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.BoundStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBoundMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.Main

namespace AbsoluteGrothendieck.UniformSenBounds.Core

theorem coboundaryBoundSingle_holds : coboundaryBoundSingle := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hB hp _ H hH a ha
  exact exists_coboundaryBound_of_not_mem S hB (TBiThm p Cp G S hp hB) H hH a ha

end AbsoluteGrothendieck.UniformSenBounds.Core
