import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Cells
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.InductiveStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.DualBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.DualBasisCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.GaussianBinomial

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem w_of_wd (hd : Wd_Cut p) : AbsoluteGrothendieck.ScaledProcyclicMoments.WeightedBoundLemma p :=
  w_of_cuts p (binomialBoundInitial_holds p) (binomialBoundDescent_of_reduction p (cyclotomic_reduction_holds p) (binomialDualWeightedBoundIff_holds p) hd (exists_isPrimitiveRoot_prime_pow p)) (cyclotomic_reduction_holds p) (binomialBoundLevelOne_holds p)

theorem w_of_val (hval : GridValueNormBound p) : AbsoluteGrothendieck.ScaledProcyclicMoments.WeightedBoundLemma p := w_of_wd p (wd_of p hval)

theorem w_main : AbsoluteGrothendieck.ScaledProcyclicMoments.WeightedBoundLemma p := w_of_val p (gridValueNormBound_holds p)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
