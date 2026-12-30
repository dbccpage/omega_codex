import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.GenericSmoothness
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.LiftUniqueness
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.LiftExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaTangentSpace
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.UniformizationData
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.Surjectivity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
namespace UnitaryShimuraModels.Done
theorem liftUniq : LiftUniq := liftUniq_of_igusaCalculus_of_zLift modelUniquenessDescent_holds wSpec igCalc relCalc isogenyDeterminedByVisibleKernel_holds ordCalc zOrd zLift
theorem liftEx : LiftEx := liftEx_of_heckeFull_of_contract modelUniquenessDescent_holds moduliObjectBaseChange_holds bcPt_holds bcHom_holds specL_holds relCalc redCalc wSpec levelStructureCalculus_holds₂ act
  entry shEx heckeFull canRat igCalc contract igRed locAlg_holds
theorem lieMdl : LieConditionConnectedLine := lieConditionConnectedLine_of_ordCalc wSpec modelUniquenessDescent_holds ordCalc
theorem uniformisationExists_holds₂ : UniformisationExists₂ := uniformisationExists_holds₃ UnitarySimilitudeShimura.un0 entry
theorem unSurj : UniformisationSurjective₃ := uniformisationSurjective_holds₃ UnitarySimilitudeShimura.un0
theorem cmPointsAlgebraic_holds₂ : CMPointsAlgebraic := cmPointsAlgebraic_holds₃ uniformisationExists_holds₂ unSurj unIff towerPointCalculus_holds shEx entry levelStructureCalculus_holds₂ relCalc act moduliObjectBaseChange_holds
theorem shVar_of'' (br : DivisionAlgebraDatumExists) (bd : PELDatumDictionary) (pe : PerEx) : UnitarySimilitudeShimura.ShVar :=
  shVar_of' br bd uniformisationExists_holds₂ cmPointsAlgebraic_holds₂ pe liftUniq liftEx lieMdl
end UnitaryShimuraModels.Done
