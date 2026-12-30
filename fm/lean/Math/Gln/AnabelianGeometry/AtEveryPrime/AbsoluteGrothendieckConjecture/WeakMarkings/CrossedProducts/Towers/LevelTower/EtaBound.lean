import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.EtaBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ClassStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ConjugationEquivariance

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem etaBoundProperty_of_orbitCountBound_atEveryPrime (hI : InAtEveryPrime p) (hdec : WeightZeroOneDecompositionAtEveryPrime p) (hnl : LevelMatricesCocycleAtEveryPrime p) (hpr : PairsPermuteClassesAtEveryPrime p) (hb0 : AncestorLimitsBaseLevelAtEveryPrime p)
    (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) : EtaBoundPropertyAtEveryPrime p :=
  etaBoundProperty_of_etaFormsAtAllLevels_atEveryPrime hI hdec hb0 hqw (Xx.etaBound_of_towerStabiliserGroup_atEveryPrime hI hyy hcnt hqw) (etaFormsAtAllLevels_of_ancestor_close_atEveryPrime hI hqw hb0 (ancestorEtaCloseToNegEta_of_orbitCountBound₂_atEveryPrime hI hnl hpr hb0 hcnt hqw))

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp

end
