import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.IdealDescentReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.ConjugationInvariance

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
theorem id_of : LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → PowerSeriesEvaluationSubalgebra → LinearisedRelationProperties → CupProductAlgebra → GoodnessMinorCriterion → IntegralFamilyIdentityPrinciple := fun an rp ek lk ck gc => id_of' an rp ek lk ck gc fun _ _ _ _ _ _ _ _ _ _ => good_family_of_conj an rp ck
end ProPGrothendieck.SurfaceGroupOuterActions.B
