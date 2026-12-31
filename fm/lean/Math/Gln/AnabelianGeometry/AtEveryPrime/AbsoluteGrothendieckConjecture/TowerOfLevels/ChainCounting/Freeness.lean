import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Freeness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.ProcyclicStabilizer


namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem freeness_of_limitSubgroupInProcyclic₇_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p)
    (hE : limitSubgroupInProcyclicAtEveryPrime p hNL) : FreenessStatementAtEveryPrime p :=
  freeness_of_procyclic_trivial₅_atEveryPrime hNL hE (procyclicLimitSubgroupTrivial_of_limitPointProperties₃_atEveryPrime hI hNL hPR hB0 hYY)

end

end AbsoluteGrothendieck.W77.ChainCounting
