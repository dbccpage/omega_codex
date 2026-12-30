import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.ConjugatePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointsOnLines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M

theorem pts_holds₂ : RationalPointProperties := by
  intro k _ _ _ _ d Ω _ _ _ t h
  exact ⟨pts_1 k d Ω t h, pts_move k d Ω t h, pts_conj k d Ω t h, pts_4 k d Ω t h, pts_5 k d Ω t h,
    pts_6 k d Ω t h, pts_7 k d Ω t h⟩

end ProPGrothendieck.SurfaceActionLimitTower.M
