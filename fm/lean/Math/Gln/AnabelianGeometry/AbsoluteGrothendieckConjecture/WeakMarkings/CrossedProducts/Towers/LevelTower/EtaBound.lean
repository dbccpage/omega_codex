import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.EtaBoundRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.EtaBoundOneLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ConjugationEquivariance

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem etaBoundProperty_of_orbitCountBound (hI : In p) (hdec : WeightZeroOneDecomposition p) (hnl : LevelMatricesCocycle p) (hpr : PairsPermuteClasses p) (hb0 : AncestorLimitsBaseLevel p)
    (hyy : LimitPointProperties p) (hcnt : OrbitCountBound p) (hqw : TowerStabiliserGroup p) : EtaBoundProperty p :=
  etaBoundProperty_of_etaFormsAtAllLevels hI hdec hb0 hqw (Xx.etaBound_of_towerStabiliserGroup hI hyy hcnt hqw) (etaFormsAtAllLevels_of_ancestor_close hI hqw hb0 (ancestorEtaCloseToNegEta_of_orbitCountBound₂ hI hnl hpr hb0 hcnt hqw))

end
end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
end
