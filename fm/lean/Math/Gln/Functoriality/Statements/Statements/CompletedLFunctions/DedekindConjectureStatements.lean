import Gln.Functoriality.Statements.Statements.CompletedLFunctions.FactorisationConductorStatements
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.DedekindConjecture
open NumberField Filter
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open AdmissibleField.In (IndFin IndInf)
open AutomorphicRepComparison (AutomorphicHypotheses AdmissibleModelClauses IsSumOfCuspidalParameters IsTemperedFamily IsSatakeFrobeniusEigenvalueFamily)
open CompletedLFunctionResults
def RegularFamilyDecomposition : Prop := WeilDeligneDictionary.ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ => SolubleTowers.Adm f → SolubleTowers.Adm k → ∃ (r o i : TotallyRealAndCMFunctoriality.Fam f) (o' : TotallyRealAndCMFunctoriality.Fam k), IsOne o ∧ IsOne o' ∧
  IndFin h o' i ∧ IndInf h o' i ∧ i = addFamily r o ∧ IsSumOfCuspidalParameters r (Module.finrank F K - 1) {0} ∧ (∀ t, IsTemperedAtEmbedding r t) ∧ HasFunctionalEquationWithPoles r 0 ∧
  IsSatakeFrobeniusEigenvalueFamily s r fun v => (TransferCuspidality.zeta F K v).erase 1
def RegularFamilyReduction : Prop := AutomorphicHypotheses → AdmissibleModelClauses → TransferCuspidality.CuspidalityInputs → DuD → RankinSelbergPairFunctionalEquation → IsobaricSumPairProperties → InfiniteLFactorGammaRealProduct → InducedFiniteFactors → InducedParameterCompatibility → RegularFamilyDecomposition
def DedekindQuotientReduction : Prop := AutomorphicHypotheses → AdmissibleModelClauses → TransferCuspidality.CuspidalityInputs → RegularFamilyDecomposition → Decay → Glue → InfiniteLFactorGammaRealProduct → DuD → IsobaricSumPairProperties → DFc → DIc → DDc → WKc → CDc → InducedFamilyParameterComparison → InducedFiniteFactors → InducedParameterCompatibility →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible F → SolubleTowers.Admissible K →
    Dedekind F K ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Quotient F rec K
def ArtinPoleReduction : Prop := AutomorphicHypotheses → LocalCorrespondence.LLC → GaloisFamilyUniqueness → RankinSelbergPairFunctionalEquation → DuD → InfiniteLFactorGammaRealProduct → DFc → DIc → DDc → InducedFiniteFactors → InducedParameterCompatibility →
  ∀ (F : Type) [Field F] [NumberField F], ArtinPole F
end CompletedLFunctionTheory
end
