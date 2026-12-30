import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchedTower.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.StepExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.ArithmeticSymmetries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspTheorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.InitialStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.VisiblePointCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.Corollaries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchedTower
variable (p : ℕ) [Fact p.Prime]

theorem crossedProduct_existence_holds_atEveryPrime : L0.GaussFieldDataExistenceAtEveryPrime p := W71.w71_Ex_atEveryPrime p

theorem transportsAndPairsExist_holds₄_atEveryPrime : L0.TransportsAndPairsExistAtEveryPrime p :=
  ⟨(AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds_atEveryPrime p).1, fun X M => ⟨((AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds_atEveryPrime p).2 X M).1,
    fun A v σ hF hN => TransportRankOne.Pair.exists_symmetry_of_twistedConjugation_atEveryPrime X M A v σ hF hN, ((AbsoluteGrothendieck.TransportRankOne.transportsAndPairsExist_holds_atEveryPrime p).2 X M).2.2⟩⟩

theorem stepsExist_holds₂_atEveryPrime : L0.StepsExistAtEveryPrime p := W72.stepsExist_of_embeddings_of_transports_atEveryPrime p (crossedProduct_existence_holds_atEveryPrime p) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (transportsAndPairsExist_holds₄_atEveryPrime p)

theorem towerFormsPoints_in_holds_atEveryPrime : TowerFormsPoints.InAtEveryPrime p :=
  { (AbsoluteGrothendieck.L0.l0_parts_atEveryPrime p).towerFormsPoints_hypotheses_hold with
    ex := crossedProduct_existence_holds_atEveryPrime p, stepEx := stepsExist_holds₂_atEveryPrime p, gal := CrossedProductTowers.galoisTheoryStatement_holds₃_atEveryPrime p, om := CrossedProductTowers.differentialOfCharacter_holds_atEveryPrime p, lam := CrossedProductTowers.gaussPointLambdaExists_holds_atEveryPrime p
    cap := CrossedProductTowers.quotientByCuspInertia_holds₃_atEveryPrime p, bas := CrossedProductTowers.placeValuesAndClasses_holds₂_atEveryPrime p, pnt := CrossedProductTowers.w76_Pnt_atEveryPrime p, cuspCondition₂ := CrossedProductTowers.w76_Cus_atEveryPrime p
    conj := CrossedProductTowers.conjugationStatement_holds₂_atEveryPrime p }

theorem towersToLine_in_holds_atEveryPrime : W77.InAtEveryPrime p :=
  { (AbsoluteGrothendieck.L0.l0_parts_atEveryPrime p).towerOfLevels_hypotheses_hold with
    ex := crossedProduct_existence_holds_atEveryPrime p, stepEx := stepsExist_holds₂_atEveryPrime p, pair := transportsAndPairsExist_holds₄_atEveryPrime p, gal := CrossedProductTowers.galoisTheoryStatement_holds₃_atEveryPrime p, om := CrossedProductTowers.differentialOfCharacter_holds_atEveryPrime p
    pnt := CrossedProductTowers.w76_Pnt_atEveryPrime p, cuspCondition₂ := CrossedProductTowers.w76_Cus_atEveryPrime p, perf := TowerFormsPoints.perfectnessStatement_holds₂_atEveryPrime p (towerFormsPoints_in_holds_atEveryPrime p) }

theorem smallSubgroupCleanQuotientRankThree_holds₃_atEveryPrime : AbsoluteGrothendieck.LevelTower.SmallSubgroupCleanQuotientRankGeThreeAtEveryPrime p := fun X hn => by
  obtain ⟨N, h1, h2⟩ := (AbsoluteGrothendieck.W83.three_cusps_holds_atEveryPrime p X).1 hn
  exact ⟨N, h1, fun V hV hle =>
    ((AbsoluteGrothendieck.W83.three_cusps_holds_atEveryPrime p X).2 V hV (((AbsoluteGrothendieck.W83.three_cusps_holds_atEveryPrime p X).2 N h1 h2).2.1 V hle)).1⟩

theorem visibleClassFromTower_holds₁₁_atEveryPrime : W82.VisibleClassFromTowerAtEveryPrime p :=
  LevelTower.visibleClassFromTower_holds₁₀_atEveryPrime p { towersToLine_in_holds_atEveryPrime p with
    ab := AbsoluteGrothendieck.LevelTower.abelRelationAnyGenus_of_levelEtaRankOne_atEveryPrime p (towersToLine_in_holds_atEveryPrime p).r1, chow := AbsoluteGrothendieck.LevelTower.chowFormAnyGenus_of_levelEtaRankOne_atEveryPrime p (towersToLine_in_holds_atEveryPrime p).r1, n3 := smallSubgroupCleanQuotientRankThree_holds₃_atEveryPrime p }

theorem branchPoint_in_holds_atEveryPrime : W82.InAtEveryPrime p :=
  { AbsoluteGrothendieck.W82.towerBranchPoint_hypotheses_atEveryPrime p with
    h := towerFormsPoints_in_holds_atEveryPrime p, pair := transportsAndPairsExist_holds₄_atEveryPrime p, step0 := W80.oneStepClusters_holds₂_atEveryPrime p, cusp := W77.cuspCondition_of_inputs_atEveryPrime (towersToLine_in_holds_atEveryPrime p)
    span := TowerFormsPoints.algebraicFormsSpan_holds₈_atEveryPrime p (towerFormsPoints_in_holds_atEveryPrime p), gens := TowerFormsPoints.generatorsOpenStabiliser_holds₃_atEveryPrime p (towerFormsPoints_in_holds_atEveryPrime p), perf := TowerFormsPoints.perfectnessStatement_holds₂_atEveryPrime p (towerFormsPoints_in_holds_atEveryPrime p)
    c3 := TowerFormsPoints.hyperplanePointGivesClass_holds₃_atEveryPrime p (towerFormsPoints_in_holds_atEveryPrime p), c3y := BranchPointCorollaries.Corollaries₂.hyperplaneClassEigensectionValues_of_valuesAtZero_atEveryPrime (towerFormsPoints_in_holds_atEveryPrime p) (AbsoluteGrothendieck.W80.eigensectionValuesAtZero_holds_atEveryPrime p)
    c7p := BranchPointCorollaries.Corollaries₂.cuspClassesMultiplicityOne_of_in_atEveryPrime (towerFormsPoints_in_holds_atEveryPrime p) }

theorem towerHasBranchPoint_holds₄_atEveryPrime : L1.TowerHasBranchPointAtEveryPrime p := W82.picardReductionImplication_holds₅_atEveryPrime p (branchPoint_in_holds_atEveryPrime p) (visibleClassFromTower_holds₁₁_atEveryPrime p)

end AbsoluteGrothendieck.WeakMarkings.U.BranchedTower
