import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.HeckeMapsAndModels
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.GenericPurity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.UniformizationData
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RealApproximation
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.InfiniteLevelPoints
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModelExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.ModelsAtPlaces
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.FiniteCoverings
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ThetaFunctionAlgebra
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.HolomorphicIntegrals
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Purity
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
namespace UnitaryShimuraModels.Done
theorem unIff : UnIff := uniformisationRelIff_holds UnitarySimilitudeShimura.un0
theorem per : UniformisationInFamilies := UnitarySimilitudeShimura.per bcEx_holds
theorem genPure_of (pe : PerEx) : GenPure :=
  genericPurity_of_hypotheses shEx shimuraFieldBaseChange_holds heckeMap genFib pe realApproximation_holds₂ UnitarySimilitudeShimura.pure unIff levelStructureCalculus_holds₂ entry relCalc
theorem genSmooth_of (pe : PerEx) (bd : PELDatumDictionary) : GenSmooth :=
  genSmooth_holds manyW_holds shEx shProj moduliObjectBaseChange_holds existsLocalSetting_holds shSmooth bd (genPure_of pe)
theorem shVar_of' (br : DivisionAlgebraDatumExists) (bd : PELDatumDictionary) (ue : UniformisationExists₂) (um : CMPointsAlgebraic) (pe : PerEx)
    (lu : LiftUniq) (le : LiftEx) (lm : LieConditionConnectedLine) : UnitarySimilitudeShimura.ShVar :=
  shVar_of UnitarySimilitudeShimura.un br bd
    (tower_exists shEx heckeMap genFib (genSmooth_of pe bd) glue_holds₂ relCalc act entry levelStructureCalculus_holds₂ bd towerPointCalculus_holds ue unIff um)
    (modelExists_of_hypotheses moduliObjectBaseChange_holds shEx levelStructureCalculus_holds₂ entry relCalc modelUniquenessDescent_holds specL_holds clos_holds redCalc wSpec igCalc igRed lu le
      locAlg_holds existsLocalSetting_holds shProj shSmooth (genPure_of pe) genFib heckeMap glue_holds₂ bd corrEx lm lieScalEx towerPointCalculus_holds
      unIff)
    modelConj_holds
    (affEx_of_hodgeBundleAmple shEx shProj hodgeBundleExists_holds₂ pe (UnitarySimilitudeShimura.amp UnitarySimilitudeShimura.poincareSeriesOnBall_holds) ampleSpread_holds hasse genFib (genSmooth_of pe bd) shimuraFieldBaseChange_holds
      moduliObjectBaseChange_holds)
    manyW_holds shEx
end UnitaryShimuraModels.Done
