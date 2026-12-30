import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.ComplexConjugation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredModuleCocycle.JointDensity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCovers.AddingCusp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCovers.TowerLift

namespace PadicSections
namespace G
namespace Kal
open B HR MultiplicityOne₂ Fin1 FinH

def FilteredFrameExists : Prop := ∀ (l : ℕ) [Fact l.Prime], ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ s s₀ : HE.GK K →* E, IsUnramifiedSection S π s → SectionFrobeniusCondition l S π c s → IsUnramifiedSection S π s₀ → ∃ (N : Subgroup π.ker) (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F)
    (_ : TotallyDisconnectedSpace F) (q : N →* F)
    (α : HE.GK K →* MulAut F), IsFilledLayer l π c N q ∧ (∀ g, InducedByConjugation π N q (s₀ g) (α g)) ∧ IsFrobeniusFrame l α (DenseFrobeniusPowers.IsMarkedFrobenius S)
def FilteredKernelComparison : Prop := ∀ (l : ℕ) [Fact l.Prime], ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ s s₀ : HE.GK K →* E, IsUnramifiedSection S π s → SectionFrobeniusCondition l S π c s → IsUnramifiedSection S π s₀ → ExistsFilledQuotient l π c s₀
def FilteredGaloisIsomorphism : Prop := ∀ (l : ℕ) [Fact l.Prime], ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ s : ℕ → HE.GK K →* E, (∀ i, IsUnramifiedSection S π (s i) ∧ SectionFrobeniusCondition l S π c (s i)) → ∃ i j, i ≠ j ∧ ∃ f ∈ π.ker, ∀ g, s j g = f * s i g * f⁻¹
def FilteredCocycleFirstStep : Prop := ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 < 2 * g₀ + n → ∀ (P : Cv l → Prop) (K : Type) [Field K] [NumberField K]
  (S : Set (ValuationSubring K)), S.Finite → FinitenessForCurvesWithProperty l g₀ n P K S → FinitenessForCurvesWithProperty l g₀ (n + 1) P K S
def Fr0AOf : Prop := NumberFieldWeightDetermination → DegreeOnePlacesDensity → CuspidalExtensionLayer → FilteredFrameExists
def FilteredKernelComparisonReduction : Prop := OuterAction₂.JointDensityConclusion → FilteredFrameExists → FilteredKernelComparison
def FilteredGaloisIsomorphismReduction : Prop := UnramifiedSectionLiftProperty → FilteredKernelComparison → FilledCuspsFinalStatement → FilteredGaloisIsomorphism
def StepAOf : Prop := FilteredGaloisIsomorphism → FilledCuspSectionWitnessDescent → OuterAction₂.WitnessTransport → OuterAction₂.WitnessesCurveMap → OuterAction₂.MarkedMapExtendsToTowers → HermiteFrobeniusOpenSubgroup → GenusOneMatchingNumberField → TowerMapIsMatch →
  (∀ n, 1 ≤ n → MatchedEverywhereOfDegreeOne n) → FilteredCocycleFirstStep


end Kal
end G
end PadicSections
