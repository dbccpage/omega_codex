import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.DegreeInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.GammaFactorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.TateIntegralProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InvariantMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiSums
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.Main
namespace CyclicBaseChange.E
theorem fz0 : DoubleTateEulerProduct := doubleTateEulerProduct_of_voronoiSumProperties schwartzTwoVariableClosure_holds wS
theorem core_of (I : AutomorphicTensorProduct.In) (M : TotallyRealFunctoriality.MbX) (hv : FieldsToEtaleAlgebras) (ht : InductionTopLevelStatement) (au : ConverseTheoremAutomorphy) (g : GeometricSide) (s : SpectralSidesAgree₂) (d : DualDatumExists) : BaseChangeToSplittingField :=
  have lt := tateLocalFunctionalEquations_of_closure I schwartzTwoVariableClosure_holds fz0
  asm I schwartzTwoVariableClosure_holds (m1 schwartzTwoVariableClosure_holds) (m2 schwartzTwoVariableClosure_holds) (oneTestFunctionSuffices_of_eulerProduct schwartzTwoVariableClosure_holds fz0) (tateIntegralCharacterIsolation_of_closure schwartzTwoVariableClosure_holds) nEx hv ht au (induction_auxiliary_statement I) (entirePartialLFunctions_holds I) (degreeOneBaseCase_of_local_factors I M schwartzTwoVariableClosure_holds fz0 lt (characterLocalFactors_of_input I))
    (infE I M schwartzTwoVariableClosure_holds fz0 lt (characterLocalFactors_of_input I)) g s d
end CyclicBaseChange.E
