import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerFamilies
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.MatrixCoefficients
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Main
namespace ArchimedeanWhittakerTheory
theorem wFam : EntireWhittakerFamily := entireWhittakerFamily_of_sectionCoefficientVector Coef.coefI
theorem mb : TensorProductLocalParameters.StrongMultiplicityOnePair := mb' wFam gx
theorem mbX : MbX := mbX' wFam gx
theorem cm_exact_gamma_product : TotallyRealFunctoriality.MbX := cm_exact_gamma_product_of_general mbX
theorem weakTensorInfinitesimalCharacter_holds (I : AutomorphicTensorProduct.In) : WeakTensorInfinitesimalCharacter := weakTensorCharacterOfGammaFactors_holds I mb
theorem t4i (C : AutomorphicTensorProduct.Core) (N : UnitaryWhittaker.NonVanS) : TensorProductLocalParameters.T4i := tempered_at_infinity_of_nonvanishing C mb N
theorem tempered_at_infinity_of_unitary_lift (C : AutomorphicTensorProduct.Core) (h : UnitaryBaseChange.ULiftK) (F : AutomorphicTensorProduct.Fl) : TensorProductLocalParameters.T4i := t4i C (UnitaryWhittaker.nonVanS_all h C.gl F)
end ArchimedeanWhittakerTheory
