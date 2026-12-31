import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (Fa Fin' IsIrreducibleAdelicSubquotient SubquotientReceivesModule)
def LocalParameterUniqueness : Prop := (∀ (n : ℕ) (β β' : SymplecticTransfer.Blocks n) a ε a' ε', Card β a → Card β' a' → (Antitone fun i => (a i).2) →
    (Antitone fun i => (a' i).2) → SharesMatrixCoefficients (realStandardModule β a ε) (realStandardModule β' a' ε') → SharesMatrixCoefficients (realStandardModule β' a' ε') (realStandardModule β a ε) →
    Finset.univ.val.map a = Finset.univ.val.map a') ∧
  ∀ (n : ℕ) (a a' : Fin n → ℤ × ℂ), (Antitone fun i => (a i).2.re) → (Antitone fun i => (a' i).2.re) →
    SharesMatrixCoefficients (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) (PrincipalSeriesSubmodule₂ fun i => chC (a' i).1 (a' i).2) →
    SharesMatrixCoefficients (PrincipalSeriesSubmodule₂ fun i => chC (a' i).1 (a' i).2) (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) →
    Finset.univ.val.map a = Finset.univ.val.map a'
def MapsToQuotientOfSubquotient : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (W V : Submodule ℂ (Fa K n)), IsIrreducibleAdelicSubquotient W V → (∀ φ ∈ V, Fin' φ) →
  AtInfinitePlacesWithProjection (K := K) fun 𝕜 _ J R => ∀ P P' : Submodule ℂ (GLFunction n 𝕜), IsGK P → IsGK P' → IsFinitelyGeneratedGK P →
    SubquotientReceivesModule W V (J n) P → SubquotientReceivesModule W V (J n) P' → ∃ N < P', IsGK N ∧ HasNonzeroMapToQuotient N P' P
def QuotientMapImplication : Prop := SmoothKFiniteClosure₂ → PlaceStructureHolds → MapsToQuotientOfSubquotient
def InfinitePlaceParameterUnique : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (W V : Submodule ℂ (Fa K n)), IsIrreducibleAdelicSubquotient W V → (∀ φ ∈ V, Fin' φ) →
  (∀ w φ φ', HasOrderedRealStandardModule (SubquotientReceivesModule W V (jR w)) φ → HasOrderedRealStandardModule (SubquotientReceivesModule W V (jR w)) φ' → φ = φ') ∧
  ∀ w φ φ', HasOrderedComplexPrincipalSeries (SubquotientReceivesModule W V (jC w)) φ → HasOrderedComplexPrincipalSeries (SubquotientReceivesModule W V (jC w)) φ' → φ = φ'
def ParameterUniquenessImplication : Prop := Flat → PrincipalSeriesFinitelyGenerated → MatrixCoefficientLinkage → LocalParameterUniqueness → MapsToQuotientOfSubquotient → InfinitePlaceParameterUnique
end InducedModule
