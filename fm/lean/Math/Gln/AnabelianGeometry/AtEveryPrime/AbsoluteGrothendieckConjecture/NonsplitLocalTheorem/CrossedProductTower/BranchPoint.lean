import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProductTower.BranchPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.StepExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.ArithmeticSymmetries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.InitialStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.AnyGenus
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ChainStatements

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductBranchPoint
variable (p : ℕ) [Fact p.Prime]

theorem crossedProduct_exists_statement_atEveryPrime : L0.GaussPointExistence₃AtEveryPrime p := W71.w71_Ex_atEveryPrime p

theorem transportsAndPairsExist_holds₅_atEveryPrime : L0.TransportsAndPairsExistAtEveryPrime p :=
  ⟨(AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds_atEveryPrime p).1, fun X M => ⟨((AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds_atEveryPrime p).2 X M).1,
    fun A v σ hF hN => TransportRankOne.Pair.exists_symmetry_eq_arith_conj_atEveryPrime X M A v σ hF hN, ((AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds_atEveryPrime p).2 X M).2.2⟩⟩

theorem stepsExist_holds₃_atEveryPrime : L0.StepsExistAtEveryPrime p := W72.stepsExist_of_embeddings_of_transports₂_atEveryPrime p (crossedProduct_exists_statement_atEveryPrime p) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (transportsAndPairsExist_holds₅_atEveryPrime p)

theorem towerFormsPoints_in_atEveryPrime : TowerFormsPoints.InAtEveryPrime p :=
  { (AbsoluteGrothendieck.L0.l0_parts_atEveryPrime p).towerFormsPoints_hypotheses_hold with
    ex := crossedProduct_exists_statement_atEveryPrime p, stepEx := stepsExist_holds₃_atEveryPrime p, gal := CrossedProductTowers.galoisTheoryStatement_holds₄_atEveryPrime p, om := CrossedProductTowers.differentialOfCharacter_holds₂_atEveryPrime p, lam := CrossedProductTowers.gaussPointLambdaExists_holds₂_atEveryPrime p
    cap := CrossedProductTowers.quotientByCuspInertia_holds₄_atEveryPrime p, bas := CrossedProductTowers.placeValuesAndClasses_holds₃_atEveryPrime p, pnt := CrossedProductTowers.points_exist_holds_atEveryPrime p, cuspCondition₂ := CrossedProductTowers.w76_Cus_atEveryPrime p
    conj := CrossedProductTowers.conjugationStatement_holds₃_atEveryPrime p }

theorem towerLevels_in_atEveryPrime : W77.InAtEveryPrime p :=
  { (AbsoluteGrothendieck.L0.l0_parts_atEveryPrime p).towerOfLevels_hypotheses_hold with
    ex := crossedProduct_exists_statement_atEveryPrime p, stepEx := stepsExist_holds₃_atEveryPrime p, pair := transportsAndPairsExist_holds₅_atEveryPrime p, gal := CrossedProductTowers.galoisTheoryStatement_holds₄_atEveryPrime p, om := CrossedProductTowers.differentialOfCharacter_holds₂_atEveryPrime p
    pnt := CrossedProductTowers.points_exist_holds_atEveryPrime p, cuspCondition₂ := CrossedProductTowers.w76_Cus_atEveryPrime p, perf := TowerFormsPoints.perfectnessStatement_holds₄_atEveryPrime p (towerFormsPoints_in_atEveryPrime p) }

theorem smallSubgroupCleanQuotientRankThree_holds₄_atEveryPrime : AbsoluteGrothendieck.LevelTower.SmallSubgroupCleanQuotientRankGeThreeAtEveryPrime p := fun X hn => by
  obtain ⟨N, h1, h2⟩ := (AbsoluteGrothendieck.W83.three_cusps_holds_atEveryPrime p X).1 hn
  exact ⟨N, h1, fun V hV hle =>
    ((AbsoluteGrothendieck.W83.three_cusps_holds_atEveryPrime p X).2 V hV (((AbsoluteGrothendieck.W83.three_cusps_holds_atEveryPrime p X).2 N h1 h2).2.1 V hle)).1⟩

theorem visibleClassFromTower_holds₁₄_atEveryPrime : W82.VisibleClassFromTowerAtEveryPrime p :=
  LevelTower.visibleClassFromTower_holds₁₃_atEveryPrime p { towerLevels_in_atEveryPrime p with
    ab := AbsoluteGrothendieck.LevelTower.abelRelationAnyGenus_of_levelEtaRankOne_atEveryPrime p (towerLevels_in_atEveryPrime p).r1, chow := AbsoluteGrothendieck.LevelTower.chowFormAnyGenus_of_levelEtaRankOne_atEveryPrime p (towerLevels_in_atEveryPrime p).r1, n3 := smallSubgroupCleanQuotientRankThree_holds₄_atEveryPrime p }

theorem towerBranchPoint_in_atEveryPrime : W82.InAtEveryPrime p :=
  { AbsoluteGrothendieck.W82.towerBranchPoint_hypotheses_atEveryPrime p with
    h := towerFormsPoints_in_atEveryPrime p, pair := transportsAndPairsExist_holds₅_atEveryPrime p, step0 := W80.oneStepClusters_holds₄_atEveryPrime p, cusp := W77.cuspCondition_of_inputs₂_atEveryPrime (towerLevels_in_atEveryPrime p)
    span := TowerFormsPoints.algebraicFormsSpan_holds₁₀_atEveryPrime p (towerFormsPoints_in_atEveryPrime p), gens := TowerFormsPoints.generatorsOpenStabiliser_holds₅_atEveryPrime p (towerFormsPoints_in_atEveryPrime p), perf := TowerFormsPoints.perfectnessStatement_holds₄_atEveryPrime p (towerFormsPoints_in_atEveryPrime p)
    c3 := TowerFormsPoints.hyperplanePointGivesClass_holds₅_atEveryPrime p (towerFormsPoints_in_atEveryPrime p), c3y := BranchPointChains.ChainStatements₂.hyperplaneClassEigensectionValues_of_atZero_atEveryPrime (towerFormsPoints_in_atEveryPrime p) (AbsoluteGrothendieck.W80.eigensectionValuesAtZero_holds_atEveryPrime p)
    c7p := BranchPointChains.ChainStatements₂.cuspClassesMultiplicityOne_of_in₂_atEveryPrime (towerFormsPoints_in_atEveryPrime p) }

theorem crossedProduct_towerHasBranchPoint_atEveryPrime : L1.TowerHasBranchPointAtEveryPrime p := W82.picardReductionImplication_holds₆_atEveryPrime p (towerBranchPoint_in_atEveryPrime p) (visibleClassFromTower_holds₁₄_atEveryPrime p)

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductBranchPoint
