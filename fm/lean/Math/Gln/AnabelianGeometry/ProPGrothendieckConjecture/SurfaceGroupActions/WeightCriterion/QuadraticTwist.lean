import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.QuadraticTwistReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConjugationFixesField

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
theorem quadraticTwistExists_of_curveWithInvolutionExists : CurveWithInvolutionExists → QuadraticTwistExists := quadraticTwistExists_of_curveWithInvolutionExists₂ fun p _ Ω Q _ _ _ M _ _ _ _ _ a b h => forall_mem_fixed_of_conj_invariant p Ω Q M a b h
end ProPGrothendieck.SurfaceActionWeightCriterion
