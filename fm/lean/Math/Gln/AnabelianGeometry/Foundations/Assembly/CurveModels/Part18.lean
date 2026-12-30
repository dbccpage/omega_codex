import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.FinitenessAtPlaces
import Gln.AnabelianGeometry.Foundations.Curves.UltrafilterLimits.LimitPlace
import Gln.AnabelianGeometry.Foundations.Curves.ReductionBasis.Main
import Gln.AnabelianGeometry.Foundations.Curves.Models.EvaluationOnIntegralFunctions
import Gln.AnabelianGeometry.Foundations.Combinatorics.BipartiteGraphFlows.Main
import Gln.AnabelianGeometry.Foundations.Valuations.MonomialValue.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Main
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_S1_of
    (hM0 : PadicSections.G.LocalCurveModels.M0)
    (hND : PadicSections.G.LocalCurveModels.NoDefect₂)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement)
    (hN4 : PadicSections.G.LocalCurveModels.N4)
    (cyclotomicLemma_Ge : PadicSections.G.LocalCurveModels.X.BoundedDegreeModelStatementA)
    (picTorsionCardCharZeroOrFinite_holds : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite)
    (hM4 : PadicSections.G.LocalCurveModels.M4)
    (hM7 : PadicSections.G.LocalCurveModels.M7) :
    PadicSections.G.LocalCurveModels.GaussModelUnitStatement ∧
    PadicSections.G.LocalCurveModels.X.BoundedDegreePointsHaveLimits ∧
    PadicSections.G.LocalCurveModels.X.WeightedOrthonormalBasis ∧
    PadicSections.G.LocalCurveModels.X.LocalElementsAreFractions ∧
    PadicSections.G.LocalCurveModels.GraphFlowStatement ∧
    PadicSections.G.LocalCurveModels.FiniteFunctionsForValuationRings ∧
    PadicSections.G.LocalCurveModels.O6e ∧
    PadicSections.G.LocalCurveModels.ValuationRingModelStatement := by
  have hDm : PadicSections.G.LocalCurveModels.GaussModelUnitStatement := PadicSections.G.LocalCurveModels.finitenessAtPlaces_of_parts hM0 hND hM1 hM2 hM3 hCn
  have cyclotomicLemma_UL : PadicSections.G.LocalCurveModels.X.BoundedDegreePointsHaveLimits := PadicSections.G.LocalCurveModels.X.ul_holds₂
  have cyclotomicLemma_OB : PadicSections.G.LocalCurveModels.X.WeightedOrthonormalBasis := PadicSections.G.LocalCurveModels.X.weightedOrthonormalBasis_of_noDefect hND
  have cyclotomicLemma_allLayersGenusZero : PadicSections.G.LocalCurveModels.X.LocalElementsAreFractions := PadicSections.G.LocalCurveModels.X.lz_of_m1 hM1
  have hFL : PadicSections.G.LocalCurveModels.GraphFlowStatement := PadicSections.G.LocalCurveModels.bipartiteGraphFlows_holds
  have hLu : PadicSections.G.LocalCurveModels.FiniteFunctionsForValuationRings := PadicSections.G.LocalCurveModels.finiteFunctionsForValuationRings_holds
  have hO6e : PadicSections.G.LocalCurveModels.O6e := PadicSections.G.LocalCurveModels.substitution_on_classes_of hN4
  have hKc2 : PadicSections.G.LocalCurveModels.ValuationRingModelStatement := PadicSections.G.LocalCurveModels.LtL_Top_holds cyclotomicLemma_Ge picTorsionCardCharZeroOrFinite_holds hM0 hM1 hM2 hM3 hM4 hM7 hCn
  exact ⟨hDm, cyclotomicLemma_UL, cyclotomicLemma_OB, cyclotomicLemma_allLayersGenusZero, hFL, hLu, hO6e, hKc2⟩
end PadicSections.G.LocalCurveModels
