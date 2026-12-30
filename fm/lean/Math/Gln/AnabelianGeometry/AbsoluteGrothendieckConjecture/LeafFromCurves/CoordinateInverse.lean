import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.CoordinatesAndLaws

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs

theorem openSubgroupInheritsHypotheses_holds : SubAuxiliaryStatement := fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
  subst_rad h1 h2 h3 h4 h5 h6

theorem coordinateSystemHasInverse_holds : CoordinateSystemHasInverse := fun _ _ _ _ h => by
  obtain ⟨W, hW, h1, h2⟩ := coord_inv h
  exact ⟨W, hW.1, h2, h1⟩

end AbsoluteGrothendieck.TiltCurvesLeaf
