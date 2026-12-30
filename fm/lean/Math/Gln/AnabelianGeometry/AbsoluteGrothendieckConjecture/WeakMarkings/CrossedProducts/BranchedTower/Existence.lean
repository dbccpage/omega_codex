import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.StepExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.ArithmeticSymmetries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.InitialStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.VisiblePointCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.Corollaries

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchedTower
variable (p : ℕ) [Fact p.Prime]

theorem crossedProduct_existence_holds : L0.GaussFieldDataExistence p := W71.w71_Ex p
theorem transportsAndPairsExist_holds₄ : L0.TransportsAndPairsExist p :=
  ⟨(AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds p).1, fun X M => ⟨((AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds p).2 X M).1,
    fun A v σ hF hN => TransportRankOne.Pair.exists_symmetry_of_twistedConjugation X M A v σ hF hN, ((AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds p).2 X M).2.2⟩⟩
theorem stepsExist_holds₂ : L0.StepsExist p := W72.stepsExist_of_embeddings_of_transports p (crossedProduct_existence_holds p) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (transportsAndPairsExist_holds₄ p)
theorem towerFormsPoints_in_holds : TowerFormsPoints.In p :=
  { (AbsoluteGrothendieck.L0.l0_parts p).towerFormsPoints_hypotheses_hold with
    ex := crossedProduct_existence_holds p, stepEx := stepsExist_holds₂ p, gal := CrossedProductTowers.galoisTheoryStatement_holds₃ p, om := CrossedProductTowers.differentialOfCharacter_holds p, lam := CrossedProductTowers.gaussPointLambdaExists_holds p
    cap := CrossedProductTowers.quotientByCuspInertia_holds₃ p, bas := CrossedProductTowers.placeValuesAndClasses_holds₂ p, pnt := CrossedProductTowers.w76_Pnt p, cuspCondition₂ := CrossedProductTowers.w76_Cus p
    conj := CrossedProductTowers.conjugationStatement_holds₂ p }
theorem towersToLine_in_holds : W77.In p :=
  { (AbsoluteGrothendieck.L0.l0_parts p).towerOfLevels_hypotheses_hold with
    ex := crossedProduct_existence_holds p, stepEx := stepsExist_holds₂ p, pair := transportsAndPairsExist_holds₄ p, gal := CrossedProductTowers.galoisTheoryStatement_holds₃ p, om := CrossedProductTowers.differentialOfCharacter_holds p
    pnt := CrossedProductTowers.w76_Pnt p, cuspCondition₂ := CrossedProductTowers.w76_Cus p, perf := TowerFormsPoints.perfectnessStatement_holds₂ p (towerFormsPoints_in_holds p) }
theorem smallSubgroupCleanQuotientRankThree_holds₃ : AbsoluteGrothendieck.LevelTower.SmallSubgroupCleanQuotientRankGeThree p := fun X hn => by
  obtain ⟨N, h1, h2⟩ := (AbsoluteGrothendieck.W83.three_cusps_holds p X).1 hn
  exact ⟨N, h1, fun V hV hle =>
    ((AbsoluteGrothendieck.W83.three_cusps_holds p X).2 V hV (((AbsoluteGrothendieck.W83.three_cusps_holds p X).2 N h1 h2).2.1 V hle)).1⟩
theorem visibleClassFromTower_holds₁₁ : W82.VisibleClassFromTower p :=
  LevelTower.visibleClassFromTower_holds₁₀ p { towersToLine_in_holds p with
    ab := AbsoluteGrothendieck.LevelTower.abelRelationAnyGenus_of_levelEtaRankOne p (towersToLine_in_holds p).r1, chow := AbsoluteGrothendieck.LevelTower.chowFormAnyGenus_of_levelEtaRankOne p (towersToLine_in_holds p).r1, n3 := smallSubgroupCleanQuotientRankThree_holds₃ p }
theorem branchPoint_in_holds : W82.In p :=
  { AbsoluteGrothendieck.W82.towerBranchPoint_hypotheses p with
    h := towerFormsPoints_in_holds p, pair := transportsAndPairsExist_holds₄ p, step0 := W80.oneStepClusters_holds₂ p, cusp := W77.cuspCondition_of_inputs (towersToLine_in_holds p)
    span := TowerFormsPoints.algebraicFormsSpan_holds₈ p (towerFormsPoints_in_holds p), gens := TowerFormsPoints.generatorsOpenStabiliser_holds₃ p (towerFormsPoints_in_holds p), perf := TowerFormsPoints.perfectnessStatement_holds₂ p (towerFormsPoints_in_holds p)
    c3 := TowerFormsPoints.hyperplanePointGivesClass_holds₃ p (towerFormsPoints_in_holds p), c3y := BranchPointCorollaries.Corollaries₂.hyperplaneClassEigensectionValues_of_valuesAtZero (towerFormsPoints_in_holds p) (AbsoluteGrothendieck.W80.eigensectionValuesAtZero_holds p)
    c7p := BranchPointCorollaries.Corollaries₂.cuspClassesMultiplicityOne_of_in (towerFormsPoints_in_holds p) }
theorem towerHasBranchPoint_holds₄ : L1.TowerHasBranchPoint p := W82.picardReductionImplication_holds₅ p (branchPoint_in_holds p) (visibleClassFromTower_holds₁₁ p)

end AbsoluteGrothendieck.WeakMarkings.U.BranchedTower
