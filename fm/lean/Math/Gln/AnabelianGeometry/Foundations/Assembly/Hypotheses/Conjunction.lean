import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.LevelImages
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.ZeroGroup
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.DegreeBoundStatements
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Statement
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.FrobeniusExtension
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.Pencil

namespace PadicSections.G.HypothesisConjunction

def PHt : Prop :=
  (PadicSections.G.ThetaVarieties.C0 → PadicSections.G.ThetaVarieties.S0a → PadicSections.G.ThetaVarieties.S0b → PadicSections.G.ThetaVarieties.S0c → PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization → PadicSections.G.ThetaVarieties.Dv → PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement → PadicSections.G.ThetaVarieties.ThetaProductStatement → PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement → PadicSections.G.ZarhinThetaJacobians.S5 → PadicSections.G.ZarhinThetaJacobians.HeightStatement) ∧
    (PadicSections.G.ThetaVarieties.C0 → PadicSections.G.ThetaVarieties.S0a → PadicSections.G.ThetaVarieties.S0b → PadicSections.G.ThetaVarieties.S0c → PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization → PadicSections.G.ThetaVarieties.Dv → PadicSections.G.ThetaVarieties.ThetaProductStatement → PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement → PadicSections.G.ZarhinThetaJacobians.S5 → PadicSections.G.ZarhinThetaJacobians.HeightAdditiveOnProducts)

def TheoremConjunctionSecond : Prop :=
  (PadicSections.G.ThetaVarieties.CurveWithFormSecondClause) ∧
    (PadicSections.G.ThetaVarieties.CurveWithFormSecondClause → PadicSections.G.ThetaVarieties.J0) ∧
    (PadicSections.G.ThetaVarieties.CurveWithFormSecondClause → PadicSections.G.ThetaVarieties.RationalSpanStatement) ∧
    (PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.Cnn) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.Fr) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause) ∧
    (PadicSections.G.ThetaVarieties.GenericValuesStatement) ∧
    (PadicSections.G.ThetaVarieties.J8 → PadicSections.G.ThetaVarieties.J8L → PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement → PadicSections.G.ThetaVarieties.J5 → PadicSections.G.ThetaVarieties.GaloisActionFirstClause → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.PlaceDivisorNinthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.JacobianTwelfthClause) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement → PadicSections.G.ThetaVarieties.Rb → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.GenericValuesStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.J5) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement → PadicSections.G.ThetaVarieties.J8 → PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement → PadicSections.G.ThetaVarieties.J8L → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.J6c) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.GenericValuesStatement → PadicSections.G.ThetaVarieties.GaloisActionFirstClause → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.J8 → PadicSections.G.ThetaVarieties.J8L → PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement → PadicSections.G.ThetaVarieties.J5 → PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement → PadicSections.G.ThetaVarieties.J6) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorNinthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorFourthStatement → PadicSections.G.ThetaVarieties.Qb → PadicSections.G.ThetaVarieties.CurveWithFormFirstStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement → PadicSections.G.ThetaVarieties.Cnn → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.J7b) ∧
    (PadicSections.G.ThetaVarieties.J5 → PadicSections.G.ThetaVarieties.GaloisActionFirstClause → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.PlaceDivisorTwelfthStatement) ∧
    (PadicSections.G.ThetaVarieties.J5 → PadicSections.G.ThetaVarieties.GaloisActionFirstClause → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement → PadicSections.G.ThetaVarieties.J6 → PadicSections.G.ThetaVarieties.GenericValuesStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.RationalPointOfUniformizer → PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement → PadicSections.G.ThetaVarieties.J8 → PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement → PadicSections.G.ThetaVarieties.J8L → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorFifteenthStatement) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.JhL) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) ∧
    (PadicSections.G.ThetaVarieties.Rb → PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) ∧
    (PadicSections.G.ThetaVarieties.QuadraticProductRelation) ∧
    (PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) ∧
    (PadicSections.G.ThetaVarieties.FunctionFieldBaseExtension → PadicSections.G.ThetaVarieties.PlaceDivisorFunctionFieldClause → PadicSections.G.ConstantFieldDescentStatement.GxD) ∧
    (PadicSections.G.FunctionFieldLFunctionRoots₂.FunctionFieldBaseChange₂) ∧
    (PadicSections.G.FunctionFieldLFunctionRoots₂.DivisorClassLevelImplication) ∧
    (PadicSections.G.FunctionFieldLFunctionRoots₂.ReductionLevelClassProperty) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement → PadicSections.G.ThetaVarieties.Rb → PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts) ∧
    (PadicSections.G.ZarhinThetaJacobians.PuE)

def TheoremConjunctionThird : Prop :=
  (PadicSections.G.ThetaVarieties.RationalSpanStatement → PadicSections.G.ThetaVarieties.CurveWithFormSecondStatement) ∧
    (PadicSections.G.ThetaVarieties.J9) ∧
    (PadicSections.G.ThetaVarieties.GenericValuesStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement) ∧
    (PadicSections.G.ThetaVarieties.FunctionFieldBaseExtension) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorNinthStatement) ∧
    (PadicSections.G.ThetaVarieties.J3c → PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement → PadicSections.G.ThetaVarieties.CurveWithFormSecondStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.GaloisActionFirstClause → PadicSections.G.ThetaVarieties.GaloisActionSecondClause) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement → PadicSections.G.ThetaVarieties.PlaceDivisorFourthStatement → PadicSections.G.ThetaVarieties.JhL → PadicSections.G.ThetaVarieties.GenericValuesStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement → PadicSections.G.ThetaVarieties.J8L → PadicSections.G.ThetaVarieties.RationalSpanStatement → PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.GaloisActionFirstClause → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorEighthStatement → PadicSections.G.ThetaVarieties.JacobianTenthClause) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement → PadicSections.G.ThetaVarieties.PlaceDivisorFourthStatement → PadicSections.G.ThetaVarieties.JhL → PadicSections.G.ThetaVarieties.GenericValuesStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement → PadicSections.G.ThetaVarieties.J8L → PadicSections.G.ThetaVarieties.RationalSpanStatement → PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.GaloisActionFirstClause → PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement → PadicSections.G.ThetaVarieties.JacobianThirteenthClause) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement → PadicSections.G.ThetaVarieties.PlaceDivisorEighthStatement → PadicSections.G.ThetaVarieties.J2) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorEighthStatement → PadicSections.G.ThetaVarieties.J3c) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement → PadicSections.G.ThetaVarieties.Qb → PadicSections.G.ThetaVarieties.PlaceDivisorEighthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.J4) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.GenericValuesStatement → PadicSections.G.ThetaVarieties.J8L) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.J8) ∧
    (PadicSections.G.ThetaVarieties.JacOf) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement → PadicSections.G.ThetaVarieties.Qb → PadicSections.G.ThetaVarieties.PlaceDivisorEighthStatement → PadicSections.G.ThetaVarieties.CurveWithFormFirstStatement) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.RationalPointOfUniformizer) ∧
    (PadicSections.G.FunctionFieldLFunctionRoots₂.PDv → PadicSections.G.ThetaVarieties.PlaceDivisorFunctionFieldClause) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorFourthStatement) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTwelfthStatement → PadicSections.G.ThetaVarieties.J5 → PadicSections.G.ThetaVarieties.J6 → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.JacobianTwelfthClause → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement → PadicSections.G.ThetaVarieties.J8 → PadicSections.G.ThetaVarieties.J8L → PadicSections.G.ThetaVarieties.PlaceDivisorFourteenthStatement) ∧
    (PadicSections.G.ThetaVarieties.Cnn → PadicSections.G.ThetaVarieties.PlaceDivisorEighthStatement) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) ∧
    (PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) ∧
    (PadicSections.G.ConstantFieldDescentStatement.GxD → PadicSections.G.ZarhinThetaJacobians.FunctionFieldBecomesCurve) ∧
    (PadicSections.G.FunctionFieldLFunctionRoots₂.PicardDivisibilityImplication) ∧
    (PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) ∧
    (PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) ∧
    (PadicSections.G.ZarhinThetaJacobians.CorrespondenceKeepsDegreeZero)

def TheoremConjunctionFourth : Prop :=
  (PadicSections.G.ThetaVarieties.PosDefQuadraticPadicRankStatement) ∧
    (PadicSections.G.ThetaVarieties.ZarhinTrickStatement) ∧
    (PadicSections.G.ThetaVarieties.ExistsTransposeMulEqNegOne) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) ∧
    (PadicSections.G.ThetaVarieties.C0 → PadicSections.G.ThetaVarieties.J5 → PadicSections.G.ThetaVarieties.J6 → PadicSections.G.ThetaVarieties.PlaceDivisorFifteenthStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.GenericValuesStatement → PadicSections.G.ThetaVarieties.J0 → PadicSections.G.ThetaVarieties.CurveWithFormFirstStatement → PadicSections.G.ThetaVarieties.J2 → PadicSections.G.ThetaVarieties.J4 → PadicSections.G.ThetaVarieties.CurveWithFormSecondStatement → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.J7a) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause → PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement → PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement → PadicSections.G.ThetaVarieties.GaloisActionFirstClause) ∧
    (PadicSections.G.ThetaVarieties.Qb) ∧
    (PadicSections.G.ThetaVarieties.Rb) ∧
    (PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) ∧
    (PadicSections.G.ThetaVarieties.Dv → PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement → PadicSections.G.ThetaVarieties.S2 → PadicSections.G.ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing) ∧
    (PadicSections.G.ZarhinThetaJacobians.ZKa → PadicSections.G.ZarhinThetaJacobians.AdjointMatrixSpanSemisimple → PadicSections.G.ZarhinThetaJacobians.SemisimpleAlgebraCase → PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts → PadicSections.G.ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing → PadicSections.G.ZarhinThetaJacobians.AutomorphismMatrixIsSimilitude → PadicSections.G.ZarhinThetaJacobians.AdjointClosedUnderOperations → PadicSections.G.ThetaVarieties.ThetaProductStatement → PadicSections.G.ZarhinThetaJacobians.TateCommutantStatement) ∧
    (PadicSections.G.ZarhinThetaJacobians.ZKm → PadicSections.G.ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing → PadicSections.G.ZarhinThetaJacobians.AutomorphismMatrixIsSimilitude → PadicSections.G.ZarhinThetaJacobians.AdjointClosedUnderOperations → PadicSections.G.ThetaVarieties.ExistsTransposeMulEqNegOne → PadicSections.G.ThetaVarieties.ZarhinTrickStatement → PadicSections.G.ThetaVarieties.ThetaProductStatement → PadicSections.G.ZarhinThetaJacobians.ZKa) ∧
    (PadicSections.G.ZarhinThetaJacobians.InfinitelyManyLevelsIsomorphic → PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices → PadicSections.G.ZarhinThetaJacobians.AutomorphismMatrixIsSimilitude → PadicSections.G.ZarhinThetaJacobians.ZKm) ∧
    (PadicSections.G.ZarhinThetaJacobians.LevelImagesFinitelyManyEquations → PadicSections.G.ZarhinThetaJacobians.EquivariantPointedMapAdditive → PadicSections.G.ZarhinThetaJacobians.HeightStatement → PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement → PadicSections.G.ThetaVarieties.S2 → PadicSections.G.ThetaVarieties.Dv → PadicSections.G.ThetaVarieties.S0a → PadicSections.G.ThetaVarieties.S0c → PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement → PadicSections.G.ZarhinThetaJacobians.InfinitelyManyLevelsIsomorphic) ∧
    (PadicSections.G.DegreeBoundStatements.RatioMovedByRootOfUnity → PadicSections.G.ZarhinThetaJacobians.LevelImagesFinitelyManyEquations) ∧
    (PadicSections.G.ZarhinThetaJacobians.F2 → PadicSections.G.DegreeBoundStatements.RatioMovedByRootOfUnity) ∧
    (PadicSections.G.ThetaVarieties.S0c → PadicSections.G.ThetaVarieties.S1 → PadicSections.G.ThetaVarieties.S2 → PadicSections.G.ThetaVarieties.S3 → PadicSections.G.ZarhinThetaJacobians.S4 → PadicSections.G.ThetaVarieties.Dv → PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement → PadicSections.G.ZarhinThetaJacobians.F2) ∧
    (PadicSections.G.ThetaVarieties.C0 → PadicSections.G.ThetaVarieties.S0c → PadicSections.G.ThetaVarieties.S0d → PadicSections.G.ThetaVarieties.S3 → PadicSections.G.ThetaVarieties.Dv → PadicSections.G.ZarhinThetaJacobians.S4) ∧
    (PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement → PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization → PadicSections.G.ZarhinThetaJacobians.EquivariantPointedMapAdditive) ∧
    (PadicSections.G.ZarhinThetaJacobians.HomFinitelyGeneratedIntegral → PadicSections.G.ZarhinThetaJacobians.AdjointClosedUnderOperations → PadicSections.G.ZarhinThetaJacobians.HeightStatement → PadicSections.G.ZarhinThetaJacobians.H0 → PadicSections.G.ZarhinThetaJacobians.ParallelogramBiadditivity → PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices → PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations → PadicSections.G.ZarhinThetaJacobians.AdjointMatrixSpanSemisimple) ∧
    (PadicSections.G.ZarhinThetaJacobians.SemisimpleAlgebraCase) ∧
    (PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement → PadicSections.G.ZarhinThetaJacobians.HeightStatement → PadicSections.G.ZarhinThetaJacobians.HeightAdditiveOnProducts → PadicSections.G.ZarhinThetaJacobians.AdjointClosedUnderOperations) ∧
    (PadicSections.G.ThetaVarieties.ThetaFunctionFirstStatement → PadicSections.G.ThetaVarieties.ThetaProductStatement → PadicSections.G.ThetaVarieties.QuadraticProductRelation → PadicSections.G.ThetaVarieties.C0 → PadicSections.G.ZarhinThetaJacobians.S5) ∧
    (PadicSections.G.ZarhinThetaJacobians.H0 → PadicSections.G.ZarhinThetaJacobians.HeightStatement → PadicSections.G.ZarhinThetaJacobians.AdjointClosedUnderOperations → PadicSections.G.ZarhinThetaJacobians.ParallelogramBiadditivity → PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices → PadicSections.G.ThetaVarieties.PosDefQuadraticPadicRankStatement → PadicSections.G.ZarhinThetaJacobians.HomFinitelyGeneratedIntegral) ∧
    (PadicSections.G.ZarhinThetaJacobians.H0) ∧
    (PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) ∧
    (PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices → PadicSections.G.ThetaVarieties.S2 → PadicSections.G.ZarhinThetaJacobians.AutomorphismMatrixIsSimilitude) ∧
    (PadicSections.G.ZarhinThetaJacobians.PhE) ∧
    (PadicSections.G.ZarhinThetaJacobians.ParallelogramBiadditivity) ∧
    (PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) ∧
    (PadicSections.G.ThetaVarieties.C0) ∧
    (PadicSections.G.ThetaVarieties.ThetaFunctionFirstStatement) ∧
    (PadicSections.G.ThetaVarieties.S0a) ∧
    (PadicSections.G.ThetaVarieties.S0b) ∧
    (PadicSections.G.ThetaVarieties.S0c) ∧
    (PadicSections.G.ThetaVarieties.S0d) ∧
    (PadicSections.G.ThetaVarieties.Dv) ∧
    (PadicSections.G.ThetaVarieties.ThetaFunctionThirdStatement) ∧
    (PadicSections.G.ThetaVarieties.S2) ∧
    (PadicSections.G.ThetaVarieties.S3) ∧
    (PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) ∧
    (PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) ∧
    (PadicSections.G.ThetaVarieties.S1) ∧
    (PadicSections.G.ThetaVarieties.ThetaProductStatement)

def ConjunctImplication : Prop :=
  (PadicSections.G.ZarhinThetaJacobians.ZarhinCorrespondenceImplication)

theorem join (hHt : PHt) (hB : TheoremConjunctionSecond) (hC : TheoremConjunctionThird) (hD : TheoremConjunctionFourth) (hZarhinCorrespondenceImplication : ConjunctImplication) (hCo : PadicSections.G.ZarhinThetaJacobians.JacobianMapsAreCorrespondences) : PadicSections.G.ZarhinThetaJacobians.ZarhinJacobianStatement := by
  obtain ⟨a_ht_of, a_htp_of⟩ := hHt
  obtain ⟨a_laurentExpansion_Cf_holds, a_j0_of, a_Jp_of_Cf, a_jR_holds, a_cnn_of, a_fr_of, a_gn_of, a_gv_of, a_jacobianTwelfthClause_of_placeDivisorStatements, a_j5_of, a_genericDimension_of, a_genericTuples_of, a_jacobianThetaSpecialization_of, a_jc_of, a_jg_of, a_determinantalThetaRationality_of, a_pv_of, a_ra_of, a_quadraticProductRelation_holds, a_ringHomExtendsToSpecialization_holds, a_constant_field_descent_of, a_functionFieldBaseChange_holds, a_divisorClassLevelImplication_holds, a_divisorClassLevel_lifting_holds, a_jG_of, a_exists_divisor_pullback⟩ := hB
  obtain ⟨a_curveWithFormSecondStatement_of_rationalSpan, a_j9_holds, a_av_of, a_bx_of, a_cr_of, a_ev_of, a_jacobianTenthClause_of_placeDivisorStatements, a_jacobianThirteenthClause_of, a_j2_of, a_thetaSymmetry_of, a_j4_of, a_relativePlaceSpecialization_of, a_j8_of, a_jacOf_of, a_ja_of, a_jh_of, a_rationalPointOfUniformizer_of, a_kp_of, a_ld_of, a_placeDivisorFourteenthStatement_of, a_uq_of, a_xs_of, a_xt_of, a_gx_of, a_picZeroDivisibleReduction_holds, a_constantReduction_holds, adelicScalar_mul_normOneProj_of, a_cg_of⟩ := hC
  obtain ⟨a_posDefQuadraticPadicRankStatement_holds, a_tk2_holds, a_zarhinTrick_Tk_holds, a_ac_of, a_thetaNetRationality_of, a_pc_of, a_quadratic_Qb_holds, a_rb_of, a_genericConstantReduction_holds, a_existsTorsionBasisWithWeilPairing_of, a_tateCommutantStatement_of_weilPairing_basis, a_zKa_of, a_zKm_of, a_pg_of, a_fw_of, a_dG_of, a_f2_of, a_s4_of, a_equivariantPointedMapAdditive_of, a_sm_of, a_semisimpleAlgebraCase_holds, a_hn_of, a_s5_of, a_rk_of, a_h0_of, a_torsionMapsHaveIntegralMatrices_holds, a_gs_of, a_exists_divisor_pushforward, exists_valuationSubring_ne_top_superset_of, a_hm_of, a_c0, a_nt, a_s0a, a_s0b, a_s0c, a_s0d, a_dv, a_ds, a_s2, a_s3, a_ps, a_cn, a_s1, a_prd⟩ := hD
  have a_thetaCorrespondenceImplication_holds := hZarhinCorrespondenceImplication
  have a_PDv : PadicSections.G.FunctionFieldLFunctionRoots₂.PDv := a_picZeroDivisibleReduction_holds a_functionFieldBaseChange_holds a_constantReduction_holds a_genericConstantReduction_holds (a_divisorClassLevelImplication_holds a_divisorClassLevel_lifting_holds)
  have b_s5 := a_s5_of a_nt a_prd a_quadraticProductRelation_holds a_c0
  have b_ht := a_ht_of a_c0 a_s0a a_s0b a_s0c a_ringHomExtendsToSpecialization_holds a_dv a_ps a_prd adelicScalar_mul_normOneProj_of b_s5
  have b_htp := a_htp_of a_c0 a_s0a a_s0b a_s0c a_ringHomExtendsToSpecialization_holds a_dv a_prd adelicScalar_mul_normOneProj_of b_s5
  have b_xt := a_xt_of a_jR_holds
  have b_jG := a_jG_of b_xt a_rb_of
  have b_tlE := a_existsTorsionBasisWithWeilPairing_of a_dv a_cn a_s2
  have b_hn := a_hn_of a_xs_of b_ht b_htp
  have b_gs := a_gs_of a_torsionMapsHaveIntegralMatrices_holds a_s2
  have b_rk := a_rk_of a_h0_of b_ht b_hn exists_valuationSubring_ne_top_superset_of a_torsionMapsHaveIntegralMatrices_holds a_posDefQuadraticPadicRankStatement_holds
  have b_sm := a_sm_of b_rk b_hn b_ht a_h0_of exists_valuationSubring_ne_top_superset_of a_torsionMapsHaveIntegralMatrices_holds a_hm_of
  have b_s4 := a_s4_of a_c0 a_s0c a_s0d a_s3 a_dv
  have b_f2 := a_f2_of a_s0c a_s1 a_s2 a_s3 b_s4 a_dv a_cn
  have b_fw := a_fw_of (a_dG_of b_f2)
  have b_equivariantPointedMapAdditive := a_equivariantPointedMapAdditive_of a_ps a_ringHomExtendsToSpecialization_holds
  have b_pg := a_pg_of b_fw b_equivariantPointedMapAdditive b_ht a_xs_of a_s2 a_dv a_s0a a_s0c adelicScalar_mul_normOneProj_of
  have b_zKm := a_zKm_of b_pg a_torsionMapsHaveIntegralMatrices_holds b_gs
  have b_zKa := a_zKa_of b_zKm b_tlE b_gs b_hn a_zarhinTrick_Tk_holds a_tk2_holds a_prd
  have b_zT := a_tateCommutantStatement_of_weilPairing_basis b_zKa b_sm a_semisimpleAlgebraCase_holds b_jG b_tlE b_gs b_hn a_prd
  have b_gx := a_gx_of (a_constant_field_descent_of a_bx_of (a_kp_of a_PDv))
  have b_ac := a_ac_of a_gn_of
  have b_pc := a_pc_of a_gn_of b_ac a_pv_of
  have b_j0 := a_j0_of a_laurentExpansion_Cf_holds
  have b_jp := a_Jp_of_Cf a_laurentExpansion_Cf_holds
  have b_jL := a_curveWithFormSecondStatement_of_rationalSpan b_jp
  have b_av := a_av_of a_gv_of a_pv_of
  have b_fr := a_fr_of a_gn_of a_pv_of b_av
  have b_cnn := a_cnn_of b_av
  have b_uq := a_uq_of b_cnn
  have b_jhL := a_determinantalThetaRationality_of a_pv_of
  have b_j8 := a_j8_of a_gn_of a_pv_of
  have b_j8L := a_relativePlaceSpecialization_of a_gn_of a_pv_of a_gv_of
  have b_ra := a_ra_of a_rb_of
  have b_j5 := a_j5_of b_ra a_rb_of b_ac a_gn_of a_gv_of a_pv_of
  have b_jc := a_jc_of b_j5 b_pc b_ac
  have b_ja := a_ja_of a_jh_of a_quadratic_Qb_holds b_uq
  have b_j2 := a_j2_of a_jh_of b_uq
  have b_j4 := a_j4_of a_jh_of a_quadratic_Qb_holds b_uq b_ac
  have b_j3c := a_thetaSymmetry_of b_uq
  have b_j7b := a_jacobianThetaSpecialization_of a_gn_of a_cr_of a_ld_of a_quadratic_Qb_holds b_ja a_jh_of b_cnn a_pv_of b_av
  have b_j6 := a_genericTuples_of a_gn_of a_pv_of b_ac a_gv_of b_pc b_av b_j8 b_j8L b_xt b_j5 a_jR_holds
  have b_j6c := a_genericDimension_of b_xt b_j8 a_jR_holds b_j8L b_av a_pv_of
  have b_j12 := a_jacobianTwelfthClause_of_placeDivisorStatements b_j8 b_j8L a_jR_holds b_j5 b_pc b_ac a_cr_of b_av
  have b_jg := a_jg_of b_j5 b_pc b_ac b_ra b_j6 a_gv_of a_pv_of (a_rationalPointOfUniformizer_of a_gn_of) b_xt b_j8 a_jR_holds b_j8L b_av
  have b_j7a := a_thetaNetRationality_of a_c0 b_j5 b_j6 b_jg a_pv_of a_gv_of b_j0 b_ja b_j2 b_j4 b_jL b_ac
  have b_j10 := a_jacobianTenthClause_of_placeDivisorStatements a_jh_of a_ld_of b_jhL a_gv_of a_pv_of b_xt b_j8L b_jp a_gn_of b_ac b_pc b_av b_uq
  have b_mv0 := a_placeDivisorFourteenthStatement_of b_jc b_j5 b_j6 a_pv_of b_j12 b_ac a_jR_holds b_j8 b_j8L
  have b_ev := a_ev_of b_j3c a_jh_of b_jL b_av a_pv_of b_pc
  have b_j13 := a_jacobianThirteenthClause_of a_jh_of a_ld_of b_jhL a_gv_of a_pv_of b_xt b_j8L b_jp a_gn_of b_ac b_pc b_av
  have b_jac : PadicSections.G.ThetaVarieties.Jac := a_jacOf_of a_c0 a_laurentExpansion_Cf_holds a_gn_of a_pv_of b_ac a_gv_of b_fr b_pc b_j0 b_j2 b_j4 b_ev b_jL b_j5 b_jc b_j6 b_j6c a_jR_holds b_j8 b_j8L b_j7a b_j7b a_j9_holds b_j10 b_mv0 b_j12 b_j13
  exact a_thetaCorrespondenceImplication_holds b_jac b_gx b_jG b_tlE b_zT b_rk hCo a_torsionMapsHaveIntegralMatrices_holds b_gs a_cg_of a_exists_divisor_pullback a_exists_divisor_pushforward a_dv b_pc a_xs_of b_ac

end PadicSections.G.HypothesisConjunction
