import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Parameters
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (Fa InIndI IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule InducedModuleAdmissible A2I HasDeterminantExponent ExtendsToCompletion FinitePlaceQuotientCondition InfinitePlaceQuotientCondition)
open RamanujanSelberg (GK Pl)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open WeilDeligneDictionary (ptOf)
def FinitePlaceLocalStatements : Prop := SupercuspidalCorrespondenceExists → ForAllCuspidalTuples fun K _ _ r m h π => ∀ v,
  (∀ τ : Rp (GLv (Fin (∑ i, m i)) v), τ.Good → IsSubquotientRep (localInducedModule π h v) τ → ∀ (k : Fld) [NumberField k] (σ : k ≃+* K)
    (π' : ∀ i, Cusp k (Fin (m i))) c, (∀ i, IsConj σ (π' i) (π i)) → ExtendsToCompletion σ v c →
    SymmetricPowerDeduction.Loc.sup (rec' (ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c τ)) = SymmetricPowerDeduction.Loc.sup (∑ i, (π' i).par (ptOf σ v))) ∧
  ∀ x : Fin r → ℝ, (∀ i, HasDeterminantExponent (π i) (x i)) → Antitone x →
    (∀ τ : Rp (GLv (Fin (∑ i, m i)) v), τ.Good → Quo (localInducedModule π h v) τ → ((∀ i, ((π i).loc v).Sph) → τ.Sph) ∧
      ∀ (k : Fld) [NumberField k] (σ : k ≃+* K) (π' : ∀ i, Cusp k (Fin (m i))) c, (∀ i, IsConj σ (π' i) (π i)) → ExtendsToCompletion σ v c →
        rec' (ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c τ) = ∑ i, (π' i).par (ptOf σ v)) ∧
    ((∀ i j, x i = x j) → IrrFn (localInducedModule π h v))
def AsLq : Prop := FinitePlaceLanglandsQuotient → FinitePlaceLocalStatements
def InducedArchimedeanParameters : Prop := ForAllCuspidalTuples fun K _ _ r m h π => (AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∃ P, IsGK P ∧ IsFinitelyGeneratedGK P ∧ IsSpannedByArchimedeanImages (J _) P (globalInducedModule π)) ∧
  ∀ x : Fin r → ℝ, (∀ i, HasDeterminantExponent (π i) (x i)) → Antitone x → ∀ V₀ < globalInducedModule π,
    (∀ w : RP K, ∃ (β : SymplecticTransfer.Blocks (∑ i, m i)) (a : _) (ε : _), Card β a ∧ Finset.univ.val.map a = ∑ i, (π i).parR w ∧
      (∀ s t, s < t → (a t).2 < (a s).2 + 1) ∧ (∀ t, ∃ i, |(a t).2 - x i| < 1 / 2) ∧
      SubquotientReceivesModule V₀ (globalInducedModule π) (jR w) (realStandardModule β a ε)) ∧
    ∀ w : CP K, ∃ a : Fin (∑ i, m i) → ℤ × ℂ, Finset.univ.val.map a = ∑ i, (π i).parC w ∧
      (∀ s t, s < t → (a t).2.re < (a s).2.re + 1) ∧ SubquotientReceivesModule V₀ (globalInducedModule π) (jC w) (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2)
def InfinitePlaceImplication : Prop := Flat → PrincipalSeriesFinitelyGenerated → InductionInStages₂ → InfinitePlaceSpanning → InducedArchimedeanParameters
def LanglandsQuotientCommonExponent : Prop := SupercuspidalCorrespondenceExists → ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))) (x : ℝ),
  (∀ i, 0 < m i ∧ HasDeterminantExponent (π i) x) → ∃ V₀ V₁, IsIrreducibleAdelicSubquotient V₀ V₁ ∧ (∀ f ∈ V₁, InIndI π f) ∧ FinitePlaceQuotientCondition π V₀ V₁ ∧ ∀ w, InfinitePlaceQuotientCondition π V₀ V₁ w
def ConstituentCuspidalSupport : Prop := SupercuspidalCorrespondenceExists → ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))) V₀ V₁,
  (∀ i, 0 < m i) → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI π f) → ∀ v, ∃ ρ : Rp (GLv (Fin (∑ i, m i)) v), ρ.Good ∧ IsSubquotientLocalComponent V₀ V₁ v ρ.π ∧
    ∀ (k : Fld) [NumberField k] (σ : k ≃+* K) (π' : ∀ i, Cusp k (Fin (m i))) c, (∀ i, IsConj σ (π' i) (π i)) → ExtendsToCompletion σ v c →
      SymmetricPowerDeduction.Loc.sup (rec' (ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c ρ)) = SymmetricPowerDeduction.Loc.sup (∑ i, (π' i).par (ptOf σ v))
def AsEnd : Prop := InducedModuleBasicProperties → IndSt → FinitePlaceSpanning → LocFin → FinitePlaceLocalStatements → (AutomorphicRepComparison.L2I ∧ ConstituentCuspidalSupport) ∧
  (A2I → InducedHasIrreducibleQuotient → FgFin → InducedArchimedeanParameters → QuotientMapComposition → (AutomorphicRepComparison.LanglandsQuotientFinitePlaces ∧ AutomorphicRepComparison.LanglandsQuotientConstantRealPart) ∧ (T5C → (T4R → LanglandsQuotientCommonExponent) ∧ (T5R → AutomorphicRepComparison.LanglandsQuotientAllPlaces)))
end InducedModule
