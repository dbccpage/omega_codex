import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.LevelBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.FormsAtEveryLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaEquivariance.Main

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem levelTowerEtaComparison_of_limitPointProperties (hI : In p) (hdec : WeightZeroOneDecomposition p) (hnl : LevelMatricesCocycle p) (hpr : PairsPermuteClasses p) (hb0 : AncestorLimitsBaseLevel p)
    (hyy : LimitPointProperties p) (hcnt : OrbitCountBound p) (hqw : TowerStabiliserGroup p) : LevelTowerEtaComparison p :=
  levelTowerEtaComparison_of_etaFormsFromLevelLimit hI hdec hb0 hqw (Xx.weightZeroFormsKillEta_of_limitPointProperties₂ hI hyy hcnt hqw) (etaFormsFromLevelLimit_of_ancestorEtaLevelBound hI hqw hb0 (ancestorEtaLevelBound_of_orbitCountBound hI hnl hpr hb0 hcnt hqw))


end
end AbsoluteGrothendieck.LevelTower.Pp
