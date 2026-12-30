import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.FreeBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspStabilizers.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaussPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Main

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem genusZeroCuspWeightNorm₂AtEveryPrime : GenusZeroCuspWeightNormAtEveryPrime p := WeightsAtCusps.genusZeroCuspWeightNorm_holds_atEveryPrime (p := p)

theorem tateAlgebraReductionAtEveryPrime : ReductionStatementAtEveryPrime p := TowerReduction₂.red_main_atEveryPrime p (w71_Ex_atEveryPrime p)

theorem cusp_properties_hold_atEveryPrime : Cus_Cut_atEveryPrime p := CP.openSubgroup_cusps_statement_atEveryPrime p

theorem placeValuesAndClassesAtEveryPrime : BasicStatementAtEveryPrime p := CP.bas_main_atEveryPrime p

theorem quotientByCuspInertia₂AtEveryPrime : QuotientByCuspInertiaAtEveryPrime p := GM.cap_main_atEveryPrime (p := p) (w71_Ex_atEveryPrime p) (cusp_properties_hold_atEveryPrime p)

theorem galoisTheory_holds_atEveryPrime : GaloisTheoryStatementAtEveryPrime p := GA.gal_main_atEveryPrime (p := p)

theorem point_properties_hold_atEveryPrime : Pnt_Cut_atEveryPrime p := GA.gauss_points_statement_of_existence_atEveryPrime (p := p) (w71_Ex_atEveryPrime p)

theorem differentialOfPadicHom₅AtEveryPrime : DifferentialOfPadicHom₄AtEveryPrime p := DE.forms_of_homomorphisms_statement_of_eta_atEveryPrime (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (galoisTheory_holds_atEveryPrime p) (point_properties_hold_atEveryPrime p)

theorem differentialOfCharacter₂AtEveryPrime : DifferentialOfCharacterAtEveryPrime p :=
  OM.differentialOfCharacter_of_inputs₂_atEveryPrime (p := p) (w71_Ex_atEveryPrime p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (galoisTheory_holds_atEveryPrime p) (point_properties_hold_atEveryPrime p) (differentialOfPadicHom₅AtEveryPrime p)

theorem conjugation_holds_atEveryPrime : ConjugationStatementAtEveryPrime p := OM.conj_main_atEveryPrime (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)

theorem gaussPointLambdaExists₂AtEveryPrime : GaussPointLambdaExistsAtEveryPrime p := LA.lam_main_atEveryPrime p (galoisTheory_holds_atEveryPrime p) (differentialOfPadicHom₅AtEveryPrime p) (cusp_properties_hold_atEveryPrime p)

theorem existsFullTower₂AtEveryPrime : ExistsFullTowerAtEveryPrime p :=
  E3.existsFullTower_of_galoisTheory_of_conjugation_atEveryPrime (p := p) (AbsoluteGrothendieck.DeterminantFactorization.surfaceSubgroupFirstProperty_holds p) (point_properties_hold_atEveryPrime p) (cusp_properties_hold_atEveryPrime p) (galoisTheory_holds_atEveryPrime p) (differentialOfCharacter₂AtEveryPrime p) (conjugation_holds_atEveryPrime p)

theorem cofinalFunctionField₂AtEveryPrime : CofinalFunctionFieldAtEveryPrime p := CuspStabilizers.cofinalFunctionField_of_galoisTheory_atEveryPrime p (galoisTheory_holds_atEveryPrime p) (differentialOfCharacter₂AtEveryPrime p) (cusp_properties_hold_atEveryPrime p)

theorem towerGenusZero₂AtEveryPrime : TowerGenusZeroAtEveryPrime p :=
  towerGenusZero_of_coordinate_of_line_atEveryPrime p (CoordinateOnTheLine.line_coordinate_statement_of_galoisTheory_atEveryPrime (p := p) (galoisTheory_holds_atEveryPrime p) (differentialOfCharacter₂AtEveryPrime p) (gaussPointLambdaExists₂AtEveryPrime p) (cusp_properties_hold_atEveryPrime p)) (LN.projectiveLine_of_galoisTheory_atEveryPrime (galoisTheory_holds_atEveryPrime p))

end AbsoluteGrothendieck.CrossedProductTowers
