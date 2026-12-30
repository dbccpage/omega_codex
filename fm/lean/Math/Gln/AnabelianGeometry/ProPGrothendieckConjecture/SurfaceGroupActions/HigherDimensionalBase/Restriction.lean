import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PlaceValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
theorem m_res : CurveIntegralElementsPointsPlaces → RationalPointProperties → DecompositionGroupConj → CommonOpenPartGerm → LineField₂ → RestrictionToLine₂ := fun cl => restriction_of_inputs fun p _ X u o t V v U w h =>
  (cl p X o u t).2.2 V v U w fun z m => by rw [h z (((cl p X o u t).1 z).1 m)]
end ProPGrothendieck.SurfaceActionLimitTower.M
