import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalTheoremGenusZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ArbitraryGenus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Unconditional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Preliminaries.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Preliminaries.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.ThreeCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.Main

namespace AbsoluteGrothendieck.W83
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.TransportRankOne
variable (p : ℕ) [Fact p.Prime]

theorem genusBound_hypotheses : In p :=
  ⟨(l0_parts p).towerFormsPoints_hypotheses_hold, gaussFieldIsometricEmbeddings_holds₂ p, leafBaseOverGaussField_holds₂ p, restrictionToSigmaRingHom_holds p, thetaEigenvalueOnJets_holds p, classDuality_holds₂ p, ConstantClassPlane.BaseExistence₃.baseExistence_holds p,
    ConstantClassPlane.Lft.lt_main p, CrossedProductTowers.cofinalFunctionField₂ p, fun M => ClassGroupPTorsion.unramifiedQuotientGenusBound_holds₃ p (Qb p) M, W80.closedFormWeightSeparation_holds p,
    W80.everyPointVisible_of_levelEtaRankOne p (transportPreservesMultiplicity_holds₃ p) (transportsAndPairsExist_holds p) (noUniversalUnramifiedNorm_holds₂ p) (levelEtaRankOne_holds₄ p), W80.eigensectionValuesAtZero_holds p, LevelTower.abelRelationAnyGenus_of_levelEtaRankOne p (levelEtaRankOne_holds₄ p)⟩
theorem cuspClassesMultiplicityOne_holds : CuspClassesMultiplicityOne p := CuspMultiplicityOne.cuspClassesMultiplicityOne_of_hypotheses (genusBound_hypotheses p).w
theorem hyperplaneClassEigensectionValues_holds : HyperplaneClassEigensectionValues p := CuspMultiplicityOne.hyperplaneClassEigensectionValues_of_valuesAtZero₂ (genusBound_hypotheses p).w (genusBound_hypotheses p).ptY
theorem three_cusps_holds : T3_Cut p := CuspsOfOpenSubgroups₂.t3_main (genusBound_hypotheses p)
theorem curveOfGenusBound_holds : CurveOfGenusBound p := En.curveOfGenusBound_of_hypotheses (genusBound_hypotheses p)

end AbsoluteGrothendieck.W83
