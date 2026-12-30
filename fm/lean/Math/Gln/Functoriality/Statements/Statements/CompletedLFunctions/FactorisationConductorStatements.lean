import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepComparison (AutomorphicHypotheses AdmissibleModelClauses)
open CompletedLFunctionResults
def AdjointFactorEveryField : Prop := AutomorphicHypotheses → AdF → AdA → DuD → DFc → DIc → DDc → ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], AdFactor F rec
def InducedConductorReduction : Prop := AutomorphicHypotheses → DuD → EpsilonInductivityDegreeZero → InducedTrivialEpsilonFormula → ConductorComparison → AdditiveCharacterUniqueness → PsiE → DFc → DIc → DDc → InducedFamilyParameterComparison → InducedFiniteFactors → InducedParameterCompatibility → ForallLocalLanglands fun ε rec =>
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], CondInd F ε rec K
def FrobeniusOperationsReduction : Prop := AutomorphicHypotheses → TransferCuspidality.CuspidalityInputs → AutomorphicRepresentation.SatLink → DDc → InducedFamilyParameterComparison → FrobOps
def DirichletComparison : Prop := AutomorphicHypotheses → DuD → PsiE → (ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], RootNumber F ε rec) →
  DedekindZetaAsAutomorphicL → CompletedLFunctionResults.Dirichlet → TrivialAndDirichletConductors
end CompletedLFunctionTheory
end
