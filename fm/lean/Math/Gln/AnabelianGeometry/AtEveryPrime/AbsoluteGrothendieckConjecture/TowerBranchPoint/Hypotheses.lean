import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Hypotheses

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.TransportRankOne
variable (p : ℕ) [Fact p.Prime]

theorem towerBranchPoint_hypotheses_atEveryPrime : InAtEveryPrime p :=
  have h := (l0_parts_atEveryPrime p).towerFormsPoints_hypotheses_hold
  { h := h, emb := gaussFieldIsometricEmbeddings_holds₂ p, eig := thetaEigenvalueOnSigma_holds_atEveryPrime p, bc := eigenbasisBaseChange_holds p, dual := classDuality_holds₂_atEveryPrime p, pair := transportsAndPairsExist_holds_atEveryPrime p
    cof := levelChainCofinal_holds₆_atEveryPrime p
    ce := ConstantClassPlane.constantClassDimensionBoundOfHypotheses_holds_atEveryPrime p ⟨leafExists_holds₂ p, w71_Ex_atEveryPrime p, gaussFieldIsometricEmbeddings_holds₂ p, leafBaseOverGaussField_holds₂_atEveryPrime p, etaEmbeddingNaturality_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p,
      thetaEigenvalueOnJets_holds_atEveryPrime p, eigenbasisBaseChange_holds p, classesOfPoint_holds₂_atEveryPrime p, classDuality_holds₂_atEveryPrime p, dualityThetaCompatibility_holds₄_atEveryPrime p⟩
    vis := W80.everyPointVisible_of_levelEtaRankOne_atEveryPrime p (transportPreservesMultiplicity_holds₃_atEveryPrime p) (transportsAndPairsExist_holds_atEveryPrime p) (noUniversalUnramifiedNorm_holds₂_atEveryPrime p) (levelEtaRankOne_holds₄_atEveryPrime p)
    r4 := W80.eigensectionValueClusterLimit_holds_atEveryPrime p, same := W80.curveUniqueness_holds_atEveryPrime p, mult := W80.coverMultiplicityFullLattice_holds_atEveryPrime p, pointProperty := W80.eigensectionValuesAtZero_holds_atEveryPrime p
    step0 := W80.oneStepClusters_holds₃_atEveryPrime p, dec := W77.weightZeroOneDecomposition_holds_atEveryPrime (l0_parts_atEveryPrime p).towerOfLevels_hypotheses_hold, cusp := W77.cuspCondition_holds₅_atEveryPrime (l0_parts_atEveryPrime p).towerOfLevels_hypotheses_hold
    pow := TowerFormsPoints.padicPowers_holds₃_atEveryPrime p, cen := TowerFormsPoints.genusZeroGroupCentreless_holds_atEveryPrime p h, span := TowerFormsPoints.algebraicFormsSpan_holds₉_atEveryPrime p h, finL := TowerFormsPoints.finiteSetInFiniteExtension_holds_atEveryPrime p h
    tw := TowerFormsPoints.twistedConjugationAction_holds₆_atEveryPrime p h, gens := TowerFormsPoints.generatorsOpenStabiliser_holds₄_atEveryPrime p h, perf := TowerFormsPoints.perfectnessStatement_holds₃_atEveryPrime p h, lim := TowerFormsPoints.limitSetNonemptyStable_holds₂
    c3 := TowerFormsPoints.hyperplanePointGivesClass_holds₄_atEveryPrime p h, c3y := W83.hyperplaneClassEigensectionValues_holds_atEveryPrime p, c7p := W83.cuspClassesMultiplicityOne_holds_atEveryPrime p
    ff := fun M => ⟨TowerFormsPoints.hyperplanePointsTendToPlace_holds _ M, TowerFormsPoints.orbitCountBound_holds₅ _ M, TowerFormsPoints.constantClassDimensionBound_holds₄ _ M⟩ }

theorem visibleClassFromTower_holds₃_atEveryPrime : VisibleClassFromTowerAtEveryPrime p := LevelTower.visibleClassFromTower_of_genusZeroTower_atEveryPrime p (l0_parts_atEveryPrime p).towerOfLevels_hypotheses_hold fun X hn => by
  obtain ⟨N, h1, h2⟩ := (W83.three_cusps_holds_atEveryPrime p X).1 hn
  exact ⟨N, h1, fun V hV hle => ((W83.three_cusps_holds_atEveryPrime p X).2 V hV (((W83.three_cusps_holds_atEveryPrime p X).2 N h1 h2).2.1 V hle)).1⟩

end AbsoluteGrothendieck.W82
