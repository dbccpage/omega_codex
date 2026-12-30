import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.CMFields
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.GL2
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.InertialCharacters
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.SelfTwists
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.ConjugateUnramifiedTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.BaseCase
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
namespace BaseChangeAndInduction.Main
open RankinSelbergTheory.Main
theorem inS : PolarisedDeformation.IsobaricInputs := PolarisedDeformation.inS isobaricStrongMultiplicityOne_holds₂ glob exponentBounds_holds wOps p1 locN bcw automorphic_induction_holds locS (localBaseChange_holds classConverseTheorem_holds) archimedeanBaseChange_holds desc locBC2' supercuspidalGlobalisation_holds₃
theorem depthZeroTypeSupercuspidal_holds₂ : DepthZeroTypeSupercuspidal := depthZeroTypeSupercuspidal_of_unramifiedTwist isobaricStrongMultiplicityOne_holds₂ wOps locN bcw locS (PolarisedDeformation.kb3.typeImpliesSupercuspidal_of_globalisation inS.sp locBC2' PolarisedDeformation.flMain supercuspidalGlobalisation_holds₃) (PolarisedDeformation.kb3.typeUnramifiedTwist_of_locBC2 inS.sp locBC2')
theorem b3l : B3l := BaseChangeAndInduction.b3l ⟨isobaricStrongMultiplicityOne_holds₂, wOps, locN, bcw, locS⟩ inS.up AutomorphicTensorProduct.fl.a21 locBC2' glob exponentBounds_holds divLoc
  (UnitaryBaseChange.main isobaricStrongMultiplicityOne_holds₂ glob ms h2).2.2.2.1 depthZeroTypeSupercuspidal_holds₂
theorem tameTypeNontrivialCharacter_holds₂ (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) : TameTypeNontrivialCharacter :=
  BaseChangeAndInduction.tameTypeNontrivialCharacter_holds b3l depthZeroTypeSupercuspidal_holds₂ (inS.seed g) localJacquetLanglandsTransfer_holds SimpleTraceFormula.div PolarisedDeformation.flMain inS.up inS.lo inS.baseChangeSupercuspidalSplit_holds isobaricStrongMultiplicityOne_holds₂ wOps locN bcw locS
theorem b3c (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) : B3c :=
  BaseChangeAndInduction.b3c b3l depthZeroTypeSupercuspidal_holds₂ (inS.seed g) localJacquetLanglandsTransfer_holds SimpleTraceFormula.div PolarisedDeformation.flMain inS.up inS.lo inS.baseChangeSupercuspidalSplit_holds isobaricStrongMultiplicityOne_holds₂ wOps locN bcw locS
theorem all : UniformPairGammaStability ∧ AutomorphicTensorProduct.Sep ∧ AutomorphicTensorProduct.SupportCharsFromGamma ∧ GammaFactorDependsOnSupports ∧ GamOps ∧ DivLoc ∧ LFactorDividesSupportProduct ∧ TameStep ∧ TameGL ∧ Glob ∧ LocalExponentBounds ∧ WeakLiftFormalProperties ∧ PoleOrderAtOneComparison ∧ UnitaryIsobaricStrongMultiplicityOne ∧
    IsobaricUnitarityCriterion ∧ WeakLiftUnitarity ∧ P1 ∧ GammaComparisonOverExtensions ∧ AutomorphicTensorProduct.GammaComparisonOfEqualSatake ∧ GammaComparisonNonunitary ∧ WeakLiftNonSplitProperties ∧ Arch ∧ TwistComponentsAgree ∧ InfOfGam ∧ InfinitesimalCharacterOfLifts ∧ ConverseTheoremClassForm ∧ BdEx ∧ BCw ∧ AIw ∧ Desc ∧ WeakLiftSplitExactness ∧
    LocalBaseChangeOfSupports ∧ LocBC2 ∧ CPS2 ∧ TateG ∧ AI2 ∧ BC2 ∧ MaassBC ∧ DepthZeroTypeSupercuspidal ∧ B3l ∧ (PolarisedDeformation.GaloisRepresentationAtSplitPlace → B3c) :=
  ⟨stab, sep, supportCharsFromGamma_holds, gamLE, gamOps, divLoc, lDiv, tameStep, tameGL, glob, exponentBounds_holds, wOps, poleX, isobaricStrongMultiplicityOne_holds₂, uniX, uniW, p1, gammaComparisonOverExtensions_holds, gammaComparison_oneField,
    gammaComparisonNonunitary_holds, locN, arch', twistComponentsAgree_holds, infOfGam', archimedeanBaseChange_holds, classConverseTheorem_holds, bdEx, bcw, automorphic_induction_holds, desc, locS, localBaseChange_holds classConverseTheorem_holds, locBC2', converseTheorem_holds, tate_thesis_unitary_hecke, ai2, bc2,
    maassBC, depthZeroTypeSupercuspidal_holds₂, b3l, b3c⟩
end BaseChangeAndInduction.Main
