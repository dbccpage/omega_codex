import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.CuspSubgroup
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.CyclicCovers
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.GroupTheorem

noncomputable section

namespace PadicSections.G.Kal

open B HR MultiplicityOne₂ Fin1 FrattiniFrame

variable {K E : Type} [Field K] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
def ExistsFilledQuotient (l : ℕ) [Fact l.Prime] {n : ℕ} {K E : Type} [Field K] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (s : HE.GK K →* E) : Prop :=
  ∃ (N : Subgroup π.ker) (U : Type) (_ : Group U) (_ : TopologicalSpace U) (_ : IsTopologicalGroup U) (_ : CompactSpace U) (_ : T2Space U)
    (_ : TotallyDisconnectedSpace U) (q : N →* U) (H : Subgroup (HE.GK K)) (β : H →* MulAut U), IsFilledLayer l π c N q ∧
    IsOpen (H : Set (HE.GK K)) ∧ (Continuous fun z : H × U => β z.1 z.2) ∧ (∀ h : H, InducedByConjugation π N q (s h) (β h)) ∧ PureGroupConclusion l U H β
def GenusAndCuspsFrameProperty : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ s s₀ : HE.GK K →* E, IsUnramifiedSection S π s → SectionFrobeniusCondition l S π c s → IsUnramifiedSection S π s₀ → ∃ (N : Subgroup π.ker) (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F)
    (_ : TotallyDisconnectedSpace F) (q : N →* F)
    (α : HE.GK K →* MulAut F), IsFilledLayer l π c N q ∧ (∀ g, InducedByConjugation π N q (s₀ g) (α g)) ∧ IsFrobeniusFrame l α (DenseFrobeniusPowers.IsMarkedFrobenius S)
def FilledCuspsSectionProperty : Prop := ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ s s₀ : HE.GK K →* E, IsUnramifiedSection S π s → SectionFrobeniusCondition l S π c s → IsUnramifiedSection S π s₀ → ExistsFilledQuotient l π c s₀
def FilledCuspsFinalStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ (s : ℕ → HE.GK K →* E) (s₀ : HE.GK K →* E), (∀ i, IsUnramifiedSection S π (s i) ∧ SectionFrobeniusCondition l S π c (s i)) → IsUnramifiedSection S π s₀ → ExistsFilledQuotient l π c s₀ →
    (∀ U : Subgroup E, IsOpen (U : Set E) → ∃ i₀, ∀ i, i₀ ≤ i → ∀ g, s i g * (s₀ g)⁻¹ ∈ U) →
    ∃ i j, i ≠ j ∧ ∃ f ∈ π.ker, ∀ g, s j g = f * s i g * f⁻¹
def GenusAndCuspsFrameReduction : Prop := OddPrimeWeightDetermination → DegreeOnePlacesDensity → CuspidalExtensionLayer → GenusAndCuspsFrameProperty
def FilledCuspsSectionReduction : Prop := ThmCPure → HypothesisKOnOpenSubgroup → GenusAndCuspsFrameProperty → FilledCuspsSectionProperty
def EndOf : Prop := DegreeOnePlacesDensity → HermiteOpenSubgroupForIndexBound → FrobeniusActionClosureProperties → AuxiliaryStatementTwentyFive → CuspidalExtensionLayer → FrobeniusContactGivesOneClass → FilledCuspsFinalStatement
def UnramifiedSectionReduction : Prop := UnramifiedSectionLiftProperty → FilledCuspsSectionProperty → FilledCuspsFinalStatement → UnramifiedSectionTheorem
def FilledCuspIsSectionWithPoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (m g₀ : ℕ) (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  GenusFrobeniusHypotheses l g₀ S π c → 2 < 2 * g₀ + m → ∀ σ : Fin m → Fin n, Function.Injective σ → ∀ i₀, i₀ ∉ Set.range σ →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
    (_ : TotallyDisconnectedSpace E') (q : E →* E') (π' : E' →* HE.GK K) (c' : Fin m → π'.ker) (s : HE.GK K →* E'),
    π'.comp q = π ∧ GenusFrobeniusHypotheses l g₀ S π' c' ∧ IsUnramifiedSection S π' s ∧ SectionFrobeniusCondition l S π' c' s ∧ ∀ e : E,
      (∀ x, x ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i₀ ↔ MulAut.conjNormal e x ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i₀) → s (π e) = q e
def AtMostTwoCuspsExample : Prop := ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ m, m ≤ 2 → ∀ (K : Type) [Field K] [NumberField K], ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
    (_ : TotallyDisconnectedSpace E)
    (π : E →* HE.GK K) (c : Fin m → π.ker) (S : Set (ValuationSubring K)) (s : HE.GK K →* E),
    S.Finite ∧ GenusFrobeniusHypotheses l ((l - 1) / 2) S π c ∧ IsUnramifiedSection S π s ∧ SectionFrobeniusCondition l S π c s
def SecOf : Prop := HermiteFrobeniusOpenSubgroup → GenusOneMatchingNumberField → FilledCuspIsSectionWithPoint
def InstOf : Prop := Fin1InstL → FilledCuspIsSectionWithPoint → AtMostTwoCuspsExample

end PadicSections.G.Kal
