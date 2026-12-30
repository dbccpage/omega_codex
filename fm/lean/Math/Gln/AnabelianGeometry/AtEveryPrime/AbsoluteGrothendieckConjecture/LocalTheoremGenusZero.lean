import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalTheoremGenusZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.NoPersistentClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Reductions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Results
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main

namespace AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem l0_parts_atEveryPrime : PartsAtEveryPrime p where
  nc := ConstantClassPlane.noConstantClassOfStep_holds_atEveryPrime p
  tr := TransportRankOne.transportPreservesMultiplicity_of_atEveryPrime p
  pair := TransportRankOne.transportsAndPairsExist_of_atEveryPrime p
  cof := TransportRankOne.levelChainCofinal_of_atEveryPrime p
  r1 := TransportRankOne.levelEtaRankOne_of_atEveryPrime p
  ab := PointsSpecialisationsForms.abelRelationGenusZero_of_gaussFieldCocycle_atEveryPrime p
  chow := PointsSpecialisationsForms.chowFormGenusZero_of_gaussFieldCocycle_atEveryPrime p
  x2 := PointsSpecialisationsForms.etaComponentsExtensionBound_of_gaussFieldCocycle_atEveryPrime p
  hi := PointsSpecialisationsForms.etaComponentsGrowthBound_of_gaussFieldCocycle_atEveryPrime p
  ch := PointsSpecialisationsForms.chowFormExistence_holds p
  hw := CrossedProductTowers.genusZeroCuspWeightNorm₂AtEveryPrime p
  pl := CrossedProductTowers.pencilGaussBound_of_chowFormExists p
  link := CrossedProductTowers.chowFormSupportEq₂ p
  pts := CrossedProductTowers.chowFormHyperplanePoints₂ p
  dim := CrossedProductTowers.chowFormSupportDimLeOne₂ p
  gen := CrossedProductTowers.generation_holds p
  cpt := CrossedProductTowers.boundedFamilyUltralimitExists₂ p
  lim := CrossedProductTowers.limitSetNonemptyStable p
  gal := CrossedProductTowers.galoisTheory_holds_atEveryPrime p
  om := CrossedProductTowers.differentialOfCharacter₂AtEveryPrime p
  lam := CrossedProductTowers.gaussPointLambdaExists₂AtEveryPrime p
  cap := CrossedProductTowers.quotientByCuspInertia₂AtEveryPrime p
  bas := CrossedProductTowers.placeValuesAndClassesAtEveryPrime p
  pnt := CrossedProductTowers.point_properties_hold_atEveryPrime p
  cuspCondition₂ := CrossedProductTowers.cusp_properties_hold_atEveryPrime p
  conj := CrossedProductTowers.conjugation_holds_atEveryPrime p
  e83 := CrossedProductTowers.existsFullTower₂AtEveryPrime p
  e91 := CrossedProductTowers.cofinalFunctionField₂AtEveryPrime p
  e92 := CrossedProductTowers.towerGenusZero₂AtEveryPrime p
  red := CrossedProductTowers.tateAlgebraReductionAtEveryPrime p
  tow := W77.visibleFormCombinationOfTowerForms_holds_atEveryPrime
  perf := TowerFormsPoints.perfectnessStatement_holds₃_atEveryPrime p
  rank := TowerFormsPoints.rankFormula_holds₂_atEveryPrime p
  tw := TowerFormsPoints.twistedConjugationAction_holds₆_atEveryPrime p
  finL := TowerFormsPoints.finiteSetInFiniteExtension_holds_atEveryPrime p
  top := TowerFormsPoints.picardReductionImplication_holds₃_atEveryPrime p

end AbsoluteGrothendieck.L0
