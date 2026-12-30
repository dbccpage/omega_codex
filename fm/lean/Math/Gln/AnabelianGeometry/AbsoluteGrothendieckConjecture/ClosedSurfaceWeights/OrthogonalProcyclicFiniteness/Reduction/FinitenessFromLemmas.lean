import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.SingleClassCrossedMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.PairwiseCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.QuadraticDefect
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.ProductSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.EdgeCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CharacterTree.Construction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.InvariantBilinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.ProcyclicCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CharacterTree.IsTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CharacterTree.Reduced

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
variable (p : ℕ) [Fact p.Prime]

theorem orthogonalProcyclicFiniteness_of_lemmas (hcoc1 : crossedMapsSingleClass p) (hfix1 : pairwiseRestrictionH1Zero p) (hsplex : existsSymmetricSplittingForm p)
    (hbinv : InvariantBilinearFormRankLeOne p) (htree : charactersFormReducedTree p) (hnpc : procyclicOfNoTwoHoms p) : OrthogonalProcyclicFiniteness p :=
  orthogonalProcyclicFiniteness_of_steps p (crossedMapsSpanModCoboundaries_of_singleClass p hcoc1) (crossedMap_restriction_of_pairwiseRestrictionH1Zero p hfix1) (productSplitting_of_existsSymmetricSplittingForm p hsplex) (quadraticDefect_of_invariantBilinearFormRankOne p hbinv)
    (quadraticDistinctRoots_holds p) htree (edgeCount_of_procyclic_of_independent_homs p hnpc (countOfTwoIndependentHoms_holds p))

theorem fin_of'' (hcoc1 : crossedMapsSingleClass p) (hfix1 : pairwiseRestrictionH1Zero p) (hsplex : existsSymmetricSplittingForm p)
    (hbinv : InvariantBilinearFormRankLeOne p) (htreec : charactersFormTree p) (hred : characterTreeReduced p) (hnpc : procyclicOfNoTwoHoms p) :
    OrthogonalProcyclicFiniteness p :=
  orthogonalProcyclicFiniteness_of_lemmas p hcoc1 hfix1 hsplex hbinv (characterTree_of_charactersFormTree_of_reduced p htreec hred) hnpc

theorem fin_of''' (hcoc1 : crossedMapsSingleClass p) (hfix1 : pairwiseRestrictionH1Zero p) (hsplex : existsSymmetricSplittingForm p)
    (htreec : charactersFormTree p) (hred : characterTreeReduced p) : OrthogonalProcyclicFiniteness p :=
  fin_of'' p hcoc1 hfix1 hsplex (AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms.invariantBilinearFormRankOne_holds p) htreec hred (AbsoluteGrothendieck.ProcyclicUniformWeights.ProcyclicCriterion.procyclicOfNoTwoHoms_holds p)

theorem fin_of'''' (hcoc1 : crossedMapsSingleClass p) (hfix1 : pairwiseRestrictionH1Zero p) (hsplex : existsSymmetricSplittingForm p) :
    OrthogonalProcyclicFiniteness p :=
  fin_of''' p hcoc1 hfix1 hsplex (AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree.charactersFormTree_holds p)
    (characterTree_reduced_of_sw p (AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree.characterTree_stoneWeierstrass_holds p))

end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
