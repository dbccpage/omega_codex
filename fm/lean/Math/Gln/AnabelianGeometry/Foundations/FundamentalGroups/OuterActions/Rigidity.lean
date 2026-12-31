import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.Finiteness

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open B HR MultiplicityOne₂ Fin1 Kal FrattiniFrame

def IsSmallForBoundedIndex {G : Type} [Group G] [TopologicalSpace G] (In : Set G) : Prop :=
  ∀ B : ℕ, ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ H' : Subgroup G, IsOpen (H' : Set G) → H'.index ≤ B → In ⊆ H' → H ≤ H'
def OuterActionRigidity : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (O : Type) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O]
    (ev : A →* MulAut F) (pr : A →* O), IsContinuousOuterAutGroup l ev pr → 5 ≤ l → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (Fr : G → ℕ → Prop), CharactersDeterminedByWeight l Fr → DenseFrobeniusPowers.RelationHasDensePrimePowers Fr → ∀ ρ : G →* O, Continuous ρ → (∀ g p, Fr g p → OuterClassLiftCondition l ev pr (ρ g) p) →
  ∀ In : Set G, IsSmallForBoundedIndex In → (∀ i ∈ In, ρ i = 1) →
  ∃ (H : Subgroup G) (TT : Finset G) (V : Set O), IsOpen (H : Set G) ∧ (∀ g ∈ TT, ∃ p, Fr g p) ∧ V ∈ nhds (1 : O) ∧
    ∀ ρ' : G →* O, Continuous ρ' → (∀ i ∈ In, ρ' i = 1) → (∀ g, ρ' g * (ρ g)⁻¹ ∈ V) →
      (∀ g ∈ TT, ∃ γ ∈ V, ρ' g = γ⁻¹ * ρ g * γ) → ∃ θ : O, ∀ g ∈ H, ρ' g = θ⁻¹ * ρ g * θ
def OuterActionFinitenessReduction : Prop := OddPrimeWeightDetermination → DegreeOnePlacesDensity → HermiteOpenSubgroupForIndexBound → FrobeniusActionClosureProperties → FrameAutomorphismProperty → PresentationGenusEqGenus → PresentedGroupAutomorphisms → PresentedGroupsComparison → ExtensionOuterMap → FiniteFrobeniusClasses → FiniteLiftsHermite →
  AuxiliaryStatementFive → OuterActionRigidity → OuterActionFinitenessCore

end OuterAction₂
end G
end PadicSections
