import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.Uniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.Additivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.ChartTransport

namespace ProPGrothendieck.PadicSimpsonCocycles
theorem lp_HF : W0 → RestrictionSmallCharts → DL → FieldOnChart₂ → FieldNaturality := fun w re dl he =>
  hf_of (hf1_of w re he (circle_charts_with_derivation_of_base w) (restriction_to_small_circles_of_base w re dl) (operatorCanonicalOnCircle_of_hypothesis w)) (hf2_of w (firstAuxiliaryReduction_of_hypotheses w re dl he)) (hf3_of w re he (circle_charts_with_derivation_of_base w) (restriction_to_small_circles_of_base w re dl) (operatorCanonicalOnCircle_of_hypothesis w))
end ProPGrothendieck.PadicSimpsonCocycles
