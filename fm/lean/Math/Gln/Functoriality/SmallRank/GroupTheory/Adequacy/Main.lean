import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.TruncatedExpLog
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.JordanSemisimpleEndomorphisms
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Burnside
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.FiniteResidualImage
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.SquareZeroPerturbation
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.CocycleExtensions
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.PolynomialTranslations
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.ExtremalExponent
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.MatrixLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.IrreducibleResidual

noncomputable section
namespace AutomorphyLifting.Q
theorem propE2 : PropE2 := propE2_of propE1
theorem propE3 : PropE3 := propE3_of propE1
theorem propE4 : PropE4 := propE4_of propE1
theorem propS : SemisimpleElementsDense := propS_of propE1 jordanDecompositionUnipotents_holds propE2 propE3 propE4 propR propS0 propS1
theorem propCas : CasimirCoboundary := propCas_of propE1 propE2 propR
theorem propT : PropT := propT_of propE1 propE2 propE3 propCl
theorem propCaseI : PropCaseI := propCaseI_of jordanDecompositionUnipotents_holds propS propCl
theorem propU2 : PropU2 := propU2_of jordanDecompositionUnipotents_holds
theorem propExt : PropExt := propExt_of propX1 propX2 propX3 propU1 propCl
theorem propX4 : PropX4 := propX4_of propT propU1 propCl
theorem propX5 : PropX5 := propX5_of propU1 propCl
theorem propA : NormalSubgroupAdditiveCharactersVanish := propA_of jordanDecompositionUnipotents_holds propS propU0 propU1 propU2 propBurn
theorem propSp : PrimeToEllElementsSpan := propSp_of jordanDecompositionUnipotents_holds propS propU0 propU1 propU2 propBurn
theorem propB : StandardModuleFirstCohomologyVanishes := propB_of jordanDecompositionUnipotents_holds propS propCas propCl propT propCaseI propExt propX4 propX5 propU0 propU1
  propU2 propBurn
theorem propDev : SmallRepH1Vanishing := propDev_of propA propB
theorem guralnick_herzig_taylor_thorne_adequacy : GuralnickHerzigTaylorThorneAdequacy := guralnickHerzigTaylorThorneAdequacy_of propA propSp propDev
theorem big_of_irreducible : BigImageOfIrreducible := big_of_irreducible_of_finiteIrreducibleAdequate guralnick_herzig_taylor_thorne_adequacy
theorem anyWeightLiftingIrreducible₂ : AnyWeightLiftingIrreducible := anyWeightLiftingIrreducible_of_bigImage big_of_irreducible
theorem monodromyLiftingIrreducible₂ : MonodromyLiftingIrreducible := monodromyLiftingIrreducible_of_bigImage big_of_irreducible
end AutomorphyLifting.Q
