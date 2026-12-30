import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.FinitePlaces
open NumberField Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open LocalHarmonicAnalysis.Lr (IsQuasiCharacter₂)
open InducedModule (GLFunction HasNonzeroMapToQuotient HasOrderedRealStandardModule HasOrderedComplexPrincipalSeries AllK ForAllCuspidalTuples globalInducedModule)
def IsIrreducibleArchimedeanSubquotient {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (N Q : Submodule ℂ (GLFunction n 𝕜)) : Prop :=
  IsGK N ∧ IsGK Q ∧ N < Q ∧ ∀ U, IsGK U → N ≤ U → U ≤ Q → U = N ∨ U = Q
def CasselmanJacquetNonvanishing : Prop := AllK fun 𝕜 _ n => ∀ χ χ' : Fin n → 𝕜 → ℂ, (∀ a, IsQuasiCharacter₂ (χ a) ∧ IsQuasiCharacter₂ (χ' a) ∧ ∀ x, x ≠ 0 → conj (χ' a x) * χ a x = 1) →
  ∀ N Q, Q ≤ PrincipalSeriesSubmodule₂ χ → IsIrreducibleArchimedeanSubquotient N Q →
    N ⊔ Submodule.span ℂ {f | ∃ (i j : Fin n) (c : 𝕜), ∃ g ∈ Q, i < j ∧ f = lieDerivativeAlong (.id _) (single i j c) g} ≠ Q ∧
    ∃ U₀ ≤ Q, FiniteDimensional ℂ U₀ ∧
      U₀ ⊔ N ⊔ Submodule.span ℂ {f | ∃ (i j : Fin n) (c : 𝕜), ∃ g ∈ Q, i < j ∧ f = lieDerivativeAlong (.id _) (single i j c) g} = Q
def CasselmanSubquotientIsQuotient : Prop := CasselmanJacquetNonvanishing → (∀ (n : ℕ) (e : Fin n → ℕ) (u : Fin n → ℂ) N Q, Q ≤ PrincipalSeriesSubmodule₂ (fun i => chR (e i) (u i)) → IsIrreducibleArchimedeanSubquotient N Q →
    ∃ (e' : Fin n → ℕ) (u' : Fin n → ℂ), HasNonzeroMapToQuotient N Q (PrincipalSeriesSubmodule₂ fun i => chR (e' i) (u' i))) ∧
  ∀ (n : ℕ) (l : Fin n → ℤ) (u : Fin n → ℂ) N Q, Q ≤ PrincipalSeriesSubmodule₂ (fun i => chC (l i) (u i)) → IsIrreducibleArchimedeanSubquotient N Q →
    ∃ (l' : Fin n → ℤ) (u' : Fin n → ℂ), HasNonzeroMapToQuotient N Q (PrincipalSeriesSubmodule₂ fun i => chC (l' i) (u' i))
def ComplexPrincipalSeriesQuotientParameter : Prop := ∀ (n : ℕ) (l : Fin n → ℤ) (u : Fin n → ℂ), ∀ N < PrincipalSeriesSubmodule₂ fun i => chC (l i) (u i), IsGK N →
  ∃ φ, HasOrderedComplexPrincipalSeries (HasNonzeroMapToQuotient N (PrincipalSeriesSubmodule₂ fun i => chC (l i) (u i))) φ
def ConstituentContainsPrincipalSubquotient : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ V₀ V₁, IsIrreducibleAdelicSubquotient V₀ V₁ → V₁ ≤ globalInducedModule π →
  (∀ w : RP K, ∃ (e : _ → ℕ) (u : _ → ℂ) (N Q : _), Q ≤ PrincipalSeriesSubmodule₂ (fun i => chR (e i) (u i)) ∧ IsIrreducibleArchimedeanSubquotient N Q ∧
    ∀ M, HasNonzeroMapToQuotient N Q M → SubquotientReceivesModule V₀ V₁ (jR w) M) ∧
  ∀ w : CP K, ∃ (l : _ → ℤ) (u : _ → ℂ) (N Q : _), Q ≤ PrincipalSeriesSubmodule₂ (fun i => chC (l i) (u i)) ∧ IsIrreducibleArchimedeanSubquotient N Q ∧
    ∀ M, HasNonzeroMapToQuotient N Q M → SubquotientReceivesModule V₀ V₁ (jC w) M
def TAf : Prop := AutomorphicHypotheses → AutomorphicRepresentation.AllRecFin
def TAa : Prop := AutomorphicHypotheses → CasselmanJacquetNonvanishing → CasselmanSubquotientIsQuotient → ComplexPrincipalSeriesQuotientParameter → ConstituentContainsPrincipalSubquotient → AutomorphicRepresentation.AllRec
end AutomorphicRepComparison
