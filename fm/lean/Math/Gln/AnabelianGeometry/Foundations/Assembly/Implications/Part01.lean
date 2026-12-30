import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.GenericMain
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Rationality
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Main
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.EffectiveRationality
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.Connectedness
import Gln.AnabelianGeometry.Foundations.Curves.Frames.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Part04
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackExistence
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.JacobianMain
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.GenericDimension
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing
import Gln.AnabelianGeometry.Foundations.Assembly.Hypotheses.Conjunction

theorem PadicSections.G.AssembledImplicationsFirst.holds : PadicSections.G.HypothesisConjunction.TheoremConjunctionSecond :=
  ⟨PadicSections.G.ThetaVarieties.laurentExpansion_Cf_holds,
    PadicSections.G.ThetaVarieties.j0_of,
    PadicSections.G.ThetaVarieties.Jp_of_Cf,
    PadicSections.G.ThetaVarieties.jR_holds,
    PadicSections.G.ThetaVarieties.cnn_of,
    PadicSections.G.ThetaVarieties.fr_of,
    PadicSections.G.ThetaVarieties.gn_holds₃,
    PadicSections.G.ThetaVarieties.genericValuesStatement_holds,
    PadicSections.G.ThetaVarieties.jacobianTwelfthClause_of_placeDivisorStatements,
    PadicSections.G.ThetaVarieties.divisorClassField_of,
    PadicSections.G.ThetaVarieties.genericDimension_of,
    PadicSections.G.ThetaVarieties.genericTuples_of,
    PadicSections.G.ThetaVarieties.jacobianThetaSpecialization_of,
    PadicSections.G.ThetaVarieties.placeDivisorTwelfthStatement_of,
    PadicSections.G.ThetaVarieties.placeDivisorFifteenthStatement_of,
    PadicSections.G.ThetaVarieties.determinantalThetaRationality_of,
    PadicSections.G.ThetaVarieties.placeDivisorSecondStatement_holds,
    PadicSections.G.ThetaVarieties.placeDivisorFifthStatement_of,
    PadicSections.G.ThetaVarieties.quadraticProductRelation_holds,
    PadicSections.G.ThetaVarieties.ringHomExtendsToSpecialization_holds,
    PadicSections.G.Assembly₄.constant_field_descent_of,
    PadicSections.G.FunctionFieldLFunctionRoots₂.functionFieldBaseChange_holds,
    PadicSections.G.FunctionFieldLFunctionRoots₂.divisorClassLevelImplication_holds,
    PadicSections.G.FunctionFieldLFunctionRoots₂.divisorClassLevel_lifting_holds,
    PadicSections.G.JacobianGenerationAssembly.generating_curves_of,
    PadicSections.G.ZarhinThetaJacobians.exists_divisor_pullback⟩
