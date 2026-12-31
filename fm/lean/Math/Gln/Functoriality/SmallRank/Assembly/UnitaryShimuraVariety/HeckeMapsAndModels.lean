import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.ForgetfulMapEtale
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.KernelOrderDegree
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.DrinfeldHomomorphism
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyKernelCount
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaSpecialFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.Smoothness
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.GaloisInvariantQuotient
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.Correspondences
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
namespace UnitaryShimuraModels.Done
theorem etFor : EtFor := EtFor_pf3 bcEx_holds bcHom_holds glue_holds₂ levelStructureCalculus_holds₂ entry relCalc
theorem heckeMap : HeckeMap := heckeMap_of etFor
theorem ordCalc : OrdCalc := ordCalc_holds
theorem fact1 : VisibleKernelByPointsAndOrder := fact1_of_ordCalc ordCalc
theorem frobOrd : FrobOrd := frobOrd_of_ordCalc ordCalc
theorem zDim : TorsionToLieMapDimensionBound := zDim_of_ordCalc ordCalc
theorem zLift : IsoLiftsOfInvariantVanishes := zLift_of_factor_of_clRigid factor_holds isogOf_holds clRigid locAlg_holds isogenyDeterminedByVisibleKernel_holds
theorem zOrd : OrdinaryInvariantVanishing := zOrd_of_ordCalc_of_zDim moduliObjectBaseChange_holds ordCalc zDim
theorem zTan : FirstOrderDeformationBound := zTan_of_zDim_of_zLift moduliObjectBaseChange_holds ordCalc zDim zLift
theorem wSpec : SpecialisationMapProperties := wSpec_of_ordCalc_of_zDim ordCalc zDim
theorem isogMdl : IsogenyReduction := isogenyReduction_of_ordCalc ordCalc
theorem igCalc : IgusaCalculus := igusaCalculus_of_isogenyReduction isogMdl wSpec locAlg_holds isogenyDeterminedByVisibleKernel_holds fact1 moduliObjectBaseChange_holds ordCalc frob_holds frobOrd
theorem igRed : IgusaOfEqualReduction := igusaOfEqualReduction_of_isogenyReduction wSpec isogMdl relCalc isogenyDeterminedByVisibleKernel_holds
theorem contract : Contract := contract_of_igusaCalculus_of_zLift modelUniquenessDescent_holds wSpec igCalc relCalc isogenyDeterminedByVisibleKernel_holds ordCalc zOrd zLift
theorem redCalc : RedCalc := redCalc_of_modelUniquenessDescent moduliObjectBaseChange_holds shEx levelStructureCalculus_holds₂ entry relCalc modelUniquenessDescent_holds specL_holds
theorem finRed : FinRed := finRed_of_isogenyReduction isogMdl wSpec isogenyDeterminedByVisibleKernel_holds fact1 moduliObjectBaseChange_holds ordCalc redCalc relCalc
theorem reduction_hypotheses : ReductionValuativeLifting.Hy := ⟨moduliObjectBaseChange_holds, shEx, levelStructureCalculus_holds₂, entry, relCalc, modelUniquenessDescent_holds, specL_holds, clos_holds⟩
theorem shSmooth : ShSmooth := shSmooth_of_zTan reduction_hypotheses zTan
theorem canRat : CanRat := canRat_of_towerPointCalculus_of_igusaCalculus towerPointCalculus_holds moduliObjectBaseChange_holds levelStructureCalculus_holds₂ relCalc igCalc entry
theorem corrEx : HeckeCorrespondenceExists₂ := corrEx_of_finRed_of_clos finRed clos_holds finCrit_holds specL_holds relCalc act entry levelStructureCalculus_holds₂
theorem hodgeBundleExists_holds₂ : HodgeBundleExists₂ := hodgeBundleExists_of_shimuraModelExists shEx moduliObjectBaseChange_holds
theorem hasse : Hasse := hasse_of_frob_of_ordCalc shEx moduliObjectBaseChange_holds frob_holds ordCalc frobOrd
theorem genFib : GenFib := genFib_holds manyW_holds shEx shProj shimuraFieldBaseChange_holds moduliObjectBaseChange_holds
end UnitaryShimuraModels.Done
