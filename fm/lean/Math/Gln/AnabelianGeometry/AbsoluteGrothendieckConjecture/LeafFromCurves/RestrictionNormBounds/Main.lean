import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.SpectralNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.Surjectivity

namespace AbsoluteGrothendieck.TiltCurvesLeaf

theorem curveRestrictionNormProperty_holds (p : ℕ) [Fact p.Prime] : CurveRestrictionNormProperty p := by
  intro hsub Fr S D hN _ hu hds hk
  exact restrictionNormBounded_of_inheritsHypotheses D hsub hN hu hds hk

theorem curveSectionProperty_holds (p : ℕ) [Fact p.Prime] : CurveSectionProperty p := by
  intro hsub hinv Fr S D hN hall _ hk
  exact restriction_surjective_of_openSubgroupInheritsHypotheses D hsub hinv hN hall hk

end AbsoluteGrothendieck.TiltCurvesLeaf
