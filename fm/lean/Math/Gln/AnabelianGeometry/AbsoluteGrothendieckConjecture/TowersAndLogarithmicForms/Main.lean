import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.CurveBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaussPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspStabilizers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.Main

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem chowFormSupportEq₂ : ChowFormSupportEq p := SplitForms.chowFormSupportEq_holds (p := p)
theorem chowFormHyperplanePoints₂ : ChowFormHyperplanePoints p := SplitForms.chowFormHyperplanePoints_holds (p := p)
theorem chowFormSupportDimLeOne₂ : ChowFormSupportDimLeOne p := SplitForms.chowFormSupportDimLeOne_holds (p := p)
theorem generation_holds : GenericPointStatement₅ p := SplitForms.generationStatement_holds (p := p)
theorem boundedFamilyUltralimitExists₂ : BoundedFamilyUltralimitExists p := LimitsOfForms.cpt_main (p := p)
theorem limitSetNonemptyStable : LimitProperties p := LimitsOfForms.lim_main (p := p)
theorem chowFormGaussHyperplaneBound₂ : ChowFormGaussHyperplaneBound p := GaussHyperplaneBound.gaussHyperplaneBound_of_hyperplanePoints (p := p) (chowFormHyperplanePoints₂ p)
theorem pencilGaussBound_of_chowFormExists (h : ChowFormExists p) : PencilGaussBound p := GaussHyperplaneBound.pencilGaussBound_of_chowFormHyperplanePoints (p := p) h (chowFormSupportEq₂ p) (chowFormHyperplanePoints₂ p)
theorem genusZeroCuspWeightNorm₂ : GenusZeroCuspWeightNorm p := WeightsAtCusps.genusZeroCuspWeightNorm_holds (p := p)
theorem markedExtensionSplits_of_ne_two (hp : p ≠ 2) : MarkedExtensionSplits₂ p := SplitExtensions.splits_main hp
theorem genusZeroTwistNormalizesCusp_of_ne_two (hp : p ≠ 2) : GenusZeroTwistNormalizesCusp p := SplitExtensions.twist_main hp
theorem tateAlgebraReduction : ReductionStatement p := TowerReduction₂.red_main p (w71_Ex p)
theorem cusp_properties_hold : Cus_Cut p := CP.openSubgroup_cusps_statement p
theorem placeValuesAndClasses : BasicStatement p := CP.bas_main p
theorem quotientByCuspInertia₂ : QuotientByCuspInertia p := GM.cap_main (p := p) (w71_Ex p) (cusp_properties_hold p)
theorem galoisTheory_holds : GaloisTheoryStatement p := GA.gal_main (p := p)
theorem point_properties_hold : Pnt_Cut p := GA.gauss_points_statement_of_existence (p := p) (w71_Ex p)
theorem differentialOfPadicHom₅ : DifferentialOfPadicHom₄ p := DE.forms_of_homomorphisms_statement_of_eta (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (galoisTheory_holds p) (point_properties_hold p)
theorem differentialOfCharacter₂ : DifferentialOfCharacter p :=
  OM.differentialOfCharacter_of_inputs₂ (p := p) (w71_Ex p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (galoisTheory_holds p) (point_properties_hold p) (differentialOfPadicHom₅ p)
theorem conjugation_holds : ConjugationStatement p := OM.conj_main (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)
theorem gaussPointLambdaExists₂ : GaussPointLambdaExists p := LA.lam_main p (galoisTheory_holds p) (differentialOfPadicHom₅ p) (cusp_properties_hold p)
theorem existsFullTower₂ : ExistsFullTower p :=
  E3.existsFullTower_of_galoisTheory_of_conjugation (p := p) (AbsoluteGrothendieck.DeterminantFactorization.surfaceSubgroupFirstProperty_holds p) (point_properties_hold p) (cusp_properties_hold p) (galoisTheory_holds p) (differentialOfCharacter₂ p) (conjugation_holds p)
theorem cofinalFunctionField₂ : CofinalFunctionField p := CuspStabilizers.cofinalFunctionField_of_galoisTheory p (galoisTheory_holds p) (differentialOfCharacter₂ p) (cusp_properties_hold p)
theorem towerGenusZero₂ : TowerGenusZero p :=
  towerGenusZero_of_coordinate_of_line p (CoordinateOnTheLine.line_coordinate_statement_of_galoisTheory (p := p) (galoisTheory_holds p) (differentialOfCharacter₂ p) (gaussPointLambdaExists₂ p) (cusp_properties_hold p)) (LN.projectiveLine_of_galoisTheory (galoisTheory_holds p))

end AbsoluteGrothendieck.CrossedProductTowers
