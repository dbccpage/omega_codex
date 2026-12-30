import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.StepExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.ArithmeticSymmetries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.InitialStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.AnyGenus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ChainStatements

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductBranchPoint
variable (p : ℕ) [Fact p.Prime]

theorem crossedProduct_exists_statement : L0.GaussPointExistence₃ p := W71.w71_Ex p
theorem transportsAndPairsExist_holds₅ : L0.TransportsAndPairsExist p :=
  ⟨(AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds p).1, fun X M => ⟨((AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds p).2 X M).1,
    fun A v σ hF hN => TransportRankOne.Pair.exists_symmetry_eq_arith_conj X M A v σ hF hN, ((AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds p).2 X M).2.2⟩⟩
theorem stepsExist_holds₃ : L0.StepsExist p := W72.stepsExist_of_embeddings_of_transports₂ p (crossedProduct_exists_statement p) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (transportsAndPairsExist_holds₅ p)
theorem towerFormsPoints_in : TowerFormsPoints.In p :=
  { (AbsoluteGrothendieck.L0.l0_parts p).towerFormsPoints_hypotheses_hold with
    ex := crossedProduct_exists_statement p, stepEx := stepsExist_holds₃ p, gal := CrossedProductTowers.galoisTheoryStatement_holds₄ p, om := CrossedProductTowers.differentialOfCharacter_holds₂ p, lam := CrossedProductTowers.gaussPointLambdaExists_holds₂ p
    cap := CrossedProductTowers.quotientByCuspInertia_holds₄ p, bas := CrossedProductTowers.placeValuesAndClasses_holds₃ p, pnt := CrossedProductTowers.points_exist_holds p, cuspCondition₂ := CrossedProductTowers.w76_Cus p
    conj := CrossedProductTowers.conjugationStatement_holds₃ p }
theorem towerLevels_in : W77.In p :=
  { (AbsoluteGrothendieck.L0.l0_parts p).towerOfLevels_hypotheses_hold with
    ex := crossedProduct_exists_statement p, stepEx := stepsExist_holds₃ p, pair := transportsAndPairsExist_holds₅ p, gal := CrossedProductTowers.galoisTheoryStatement_holds₄ p, om := CrossedProductTowers.differentialOfCharacter_holds₂ p
    pnt := CrossedProductTowers.points_exist_holds p, cuspCondition₂ := CrossedProductTowers.w76_Cus p, perf := TowerFormsPoints.perfectnessStatement_holds₄ p (towerFormsPoints_in p) }
theorem smallSubgroupCleanQuotientRankThree_holds₄ : AbsoluteGrothendieck.LevelTower.SmallSubgroupCleanQuotientRankGeThree p := fun X hn => by
  obtain ⟨N, h1, h2⟩ := (AbsoluteGrothendieck.W83.three_cusps_holds p X).1 hn
  exact ⟨N, h1, fun V hV hle =>
    ((AbsoluteGrothendieck.W83.three_cusps_holds p X).2 V hV (((AbsoluteGrothendieck.W83.three_cusps_holds p X).2 N h1 h2).2.1 V hle)).1⟩
theorem visibleClassFromTower_holds₁₄ : W82.VisibleClassFromTower p :=
  LevelTower.visibleClassFromTower_holds₁₃ p { towerLevels_in p with
    ab := AbsoluteGrothendieck.LevelTower.abelRelationAnyGenus_of_levelEtaRankOne p (towerLevels_in p).r1, chow := AbsoluteGrothendieck.LevelTower.chowFormAnyGenus_of_levelEtaRankOne p (towerLevels_in p).r1, n3 := smallSubgroupCleanQuotientRankThree_holds₄ p }
theorem towerBranchPoint_in : W82.In p :=
  { AbsoluteGrothendieck.W82.towerBranchPoint_hypotheses p with
    h := towerFormsPoints_in p, pair := transportsAndPairsExist_holds₅ p, step0 := W80.oneStepClusters_holds₄ p, cusp := W77.cuspCondition_of_inputs₂ (towerLevels_in p)
    span := TowerFormsPoints.algebraicFormsSpan_holds₁₀ p (towerFormsPoints_in p), gens := TowerFormsPoints.generatorsOpenStabiliser_holds₅ p (towerFormsPoints_in p), perf := TowerFormsPoints.perfectnessStatement_holds₄ p (towerFormsPoints_in p)
    c3 := TowerFormsPoints.hyperplanePointGivesClass_holds₅ p (towerFormsPoints_in p), c3y := BranchPointChains.ChainStatements₂.hyperplaneClassEigensectionValues_of_atZero (towerFormsPoints_in p) (AbsoluteGrothendieck.W80.eigensectionValuesAtZero_holds p)
    c7p := BranchPointChains.ChainStatements₂.cuspClassesMultiplicityOne_of_in₂ (towerFormsPoints_in p) }
theorem crossedProduct_towerHasBranchPoint : L1.TowerHasBranchPoint p := W82.picardReductionImplication_holds₆ p (towerBranchPoint_in p) (visibleClassFromTower_holds₁₄ p)

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductBranchPoint
