import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Hypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.TransportRankOne
variable (p : ℕ) [Fact p.Prime]

theorem towerBranchPoint_hypotheses : In p :=
  have h := (l0_parts p).towerFormsPoints_hypotheses_hold
  { h := h, emb := gaussFieldIsometricEmbeddings_holds₂ p, eig := thetaEigenvalueOnSigma_holds p, bc := eigenbasisBaseChange_holds p, dual := classDuality_holds₂ p, pair := transportsAndPairsExist_holds p
    cof := levelChainCofinal_holds₆ p
    ce := ConstantClassPlane.constantClassDimensionBoundOfHypotheses_holds p ⟨leafExists_holds₂ p, w71_Ex p, gaussFieldIsometricEmbeddings_holds₂ p, leafBaseOverGaussField_holds₂ p, etaEmbeddingNaturality_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p,
      thetaEigenvalueOnJets_holds p, eigenbasisBaseChange_holds p, classesOfPoint_holds₂ p, classDuality_holds₂ p, dualityThetaCompatibility_holds₄ p⟩
    vis := W80.everyPointVisible_of_levelEtaRankOne p (transportPreservesMultiplicity_holds₃ p) (transportsAndPairsExist_holds p) (noUniversalUnramifiedNorm_holds₂ p) (levelEtaRankOne_holds₄ p)
    r4 := W80.eigensectionValueClusterLimit_holds p, same := W80.curveUniqueness_holds p, mult := W80.coverMultiplicityFullLattice_holds p, pointProperty := W80.eigensectionValuesAtZero_holds p
    step0 := W80.oneStepClusters_holds₃ p, dec := W77.weightZeroOneDecomposition_holds (l0_parts p).towerOfLevels_hypotheses_hold, cusp := W77.cuspCondition_holds₅ (l0_parts p).towerOfLevels_hypotheses_hold
    pow := TowerFormsPoints.padicPowers_holds₃ p, cen := TowerFormsPoints.genusZeroGroupCentreless_holds p h, span := TowerFormsPoints.algebraicFormsSpan_holds₉ p h, finL := TowerFormsPoints.finiteSetInFiniteExtension_holds p h
    tw := TowerFormsPoints.twistedConjugationAction_holds₆ p h, gens := TowerFormsPoints.generatorsOpenStabiliser_holds₄ p h, perf := TowerFormsPoints.perfectnessStatement_holds₃ p h, lim := TowerFormsPoints.limitSetNonemptyStable_holds₂
    c3 := TowerFormsPoints.hyperplanePointGivesClass_holds₄ p h, c3y := W83.hyperplaneClassEigensectionValues_holds p, c7p := W83.cuspClassesMultiplicityOne_holds p
    ff := fun M => ⟨TowerFormsPoints.hyperplanePointsTendToPlace_holds _ M, TowerFormsPoints.orbitCountBound_holds₅ _ M, TowerFormsPoints.constantClassDimensionBound_holds₄ _ M⟩ }

theorem visibleClassFromTower_holds₃ : VisibleClassFromTower p := LevelTower.visibleClassFromTower_of_genusZeroTower p (l0_parts p).towerOfLevels_hypotheses_hold fun X hn => by
  obtain ⟨N, h1, h2⟩ := (W83.three_cusps_holds p X).1 hn
  exact ⟨N, h1, fun V hV hle => ((W83.three_cusps_holds p X).2 V hV (((W83.three_cusps_holds p X).2 N h1 h2).2.1 V hle)).1⟩

end AbsoluteGrothendieck.W82
