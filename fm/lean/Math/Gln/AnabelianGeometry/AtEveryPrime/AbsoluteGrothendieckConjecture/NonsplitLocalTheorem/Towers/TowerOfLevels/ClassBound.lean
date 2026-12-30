import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.ClassBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.ClassStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.ConjugationEquivariance

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem towerPointProperty_of_orbitCountBound_atEveryPrime (hI : InAtEveryPrime p) (hdec : WeightZeroOneDecompositionAtEveryPrime p) (hnl : LevelMatricesCocycleAtEveryPrime p) (hpr : PairsPermuteClassesAtEveryPrime p) (hb0 : AncestorLimitsBaseLevelAtEveryPrime p)
    (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) : TowerPointPropertyAtEveryPrime p :=
  towerPointProperty_of_liftForms_atEveryPrime hI hdec hb0 hqw (Xx.weightZeroFormsVanishOnLift_holds_atEveryPrime hI hyy hcnt hqw) (liftFormsAtEveryLevel_of_ancestorClose_atEveryPrime hI hqw hb0 (ancestorCloseToNegLift_holds_atEveryPrime hI hnl hpr hb0 hcnt hqw))

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp

end
