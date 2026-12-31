import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.LevelBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.FormsAllLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.Reduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Equivariance.Main

namespace AbsoluteGrothendieck.W77.ClassPeriods
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem classPeriodProperty_of_orbitCount (hI : In p) (hdec : WeightZeroOneDecomposition p) (hnl : LevelMatricesCocycle p) (hpr : PairsPermuteClasses p) (hb0 : AncestorLimitsBaseLevel p)
    (hyy : LimitPointProperties p) (hcnt : OrbitCountBound p) (hqw : TowerStabiliserGroup p) : ClassPeriodProperty p :=
  classPeriodProperty_of_etaForms hI hdec hb0 hqw (PeriodEquivariance.weightZeroFormsKillEta_of_orbitCount hI hyy hcnt hqw) (etaFormsAtEveryLevel_of_close hI hqw hb0 (ancestorEtaCloseToNegEta_of_orbitCount hI hnl hpr hb0 hcnt hqw))


end
end AbsoluteGrothendieck.W77.ClassPeriods
