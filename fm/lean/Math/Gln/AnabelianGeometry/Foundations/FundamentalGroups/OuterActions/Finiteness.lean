import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.MatchedSubsequence
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FoxCoordinates
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.TraceFormula
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Statements

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open B HR MultiplicityOne₂ Fin1 Kal FrattiniFrame
section
variable {F A O : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group A] [TopologicalSpace A] [Group O] [TopologicalSpace O]
def IsContinuousOuterAutGroup (l : ℕ) (ev : A →* MulAut F) (pr : A →* O) : Prop :=
  Function.Injective ev ∧ (Continuous fun q : A × F => ev q.1 q.2) ∧ (∀ φ : MulAut F, Continuous φ → φ ∈ ev.range) ∧
  Continuous pr ∧ Function.Surjective pr ∧ (∀ a : A, pr a = 1 ↔ ∃ f : F, ev a = MulAut.conj f) ∧
  ∀ V ∈ nhds (1 : A), ∃ m : ℕ, ∀ a : A, (∀ f : F, f⁻¹ * ev a f ∈ frattiniSeries₂ F l m) → a ∈ V
def OuterClassLiftCondition (l : ℕ) (ev : A →* MulAut F) (pr : A →* O) (o : O) (Q : ℕ) : Prop := ∃ a : A, pr a = o ∧ Gd l (ev a) Q
def IsUnramifiedCurveFrobeniusAction (l : ℕ) (ev : A →* MulAut F) (pr : A →* O) {K : Type} [Field K] (S : Set (ValuationSubring K)) (ρ : HE.GK K →* O) : Prop :=
  Continuous ρ ∧ (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ i : HE.GK K, HE.InertAt i u → ρ i = 1) ∧
  ∀ (g : HE.GK K) (p : ℕ), DenseFrobeniusPowers.IsMarkedFrobenius S g p → OuterClassLiftCondition l ev pr (ρ g) p
end
def OuterActionsFiniteNoCusps : Prop := ∀ (l g₀ : ℕ), l.Prime → 5 ≤ l → 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)] (π : ∀ i, E i →* HE.GK K),
    (∀ i, GenusFrobeniusHypotheses l g₀ S (π i) (Fin.elim0 : Fin 0 → _)) → ∃ i j, i ≠ j ∧ ∃ Ps : E i ≃ₜ* E j, ∀ e, π j (Ps e) = π i e
def OuterActionFinitenessCore : Prop := ∀ (l g₀ : ℕ), l.Prime → 5 ≤ l → 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)] (π : ∀ i, E i →* HE.GK K),
    (∀ i, GenusFrobeniusHypotheses l g₀ S (π i) (Fin.elim0 : Fin 0 → _)) → ∃ (H : Subgroup (HE.GK K)) (φ : ℕ → ℕ), IsOpen (H : Set (HE.GK K)) ∧ StrictMono φ ∧
    ∀ i, ∃ ga, ∀ g ∈ H, MatchesOuterAction (π (φ 0)) (π (φ i)) ga g
def PresentedGroupAutomorphisms : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (g : ℕ) (x : J g → F), IsPresented l F x {surfaceWord g} →
  ∃ (A : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A) (_ : CompactSpace A) (_ : T2Space A)
    (_ : TotallyDisconnectedSpace A) (O : Type) (_ : Group O) (_ : TopologicalSpace O) (_ : IsTopologicalGroup O) (_ : CompactSpace O) (_ : T2Space O)
    (_ : TotallyDisconnectedSpace O) (ev : A →* MulAut F) (pr : A →* O), IsContinuousOuterAutGroup l ev pr
def PresentedGroupsComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Finite ι] (R : Set (FreeGroup ι)) (F F' : Type) [Group F] [TopologicalSpace F] [Group F']
  [TopologicalSpace F'] (x : ι → F) (x' : ι → F'), IsPresented l F x R → IsPresented l F' x' R → ∃ b : F ≃ₜ* F', ∀ i, b (x i) = x' i
def ExtensionOuterMap : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (O : Type) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O]
    (ev : A →* MulAut F) (pr : A →* O), IsContinuousOuterAutGroup l ev pr → ∀ (g₀ : ℕ), 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K), GenusFrobeniusHypotheses l g₀ S π (Fin.elim0 : Fin 0 → _) → ∀ b : π.ker ≃ₜ* F,
    ∃ ρ : HE.GK K →* O, IsUnramifiedCurveFrobeniusAction l ev pr S ρ ∧ ∀ e : E, ∃ a : A, pr a = ρ (π e) ∧ ∀ y, ev a (b y) = b (MulAut.conjNormal e y)
def FiniteCurvesOfGenus : Prop := ∀ (l : ℕ) [Fact l.Prime] (g Q : ℕ) (C : ℕ → Cv l) (ph : ∀ i, twT (C i).k (C i).L (C i).A l ∅ ≃+* twT (C i).k (C i).L (C i).A l ∅), 2 ≤ g →
  (∀ i, IsGenus (C i).k (C i).L g ∧ twFrob Q (ph i)) → ∃ i j, i ≠ j ∧ ∃ (Th : twT (C i).k (C i).L (C i).A l ∅ ≃+* twT (C j).k (C j).L (C j).A l ∅) (th : (C i).L ≃+* (C j).L),
    (∀ y, Th (algebraMap _ _ y) = algebraMap _ _ (th y)) ∧ ∀ y : (C i).L, Th (ph i (algebraMap _ _ y)) = ph j (Th (algebraMap _ _ y))
def FiniteFrobeniusClasses : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (O : Type) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O]
    (ev : A →* MulAut F) (pr : A →* O), IsContinuousOuterAutGroup l ev pr → ∀ Q : ℕ, ∃ R : Finset O, ∀ o : O, OuterClassLiftCondition l ev pr o Q ↔ ∃ r ∈ R, IsConj r o
def FiniteLiftsHermite : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → ∀ (O : Type) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O]
  (N : ℕ → Subgroup O), (∀ m, IsOpen (N m : Set O)) → (⨅ m, N m) = ⊥ → ∀ ρ : ℕ → HE.GK K →* O, (∀ i, Continuous (ρ i) ∧
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ σ : HE.GK K, HE.InertAt σ u → ρ i σ = 1) →
  ∃ (φ : ℕ → ℕ) (ρ₀ : HE.GK K →* O), StrictMono φ ∧ Continuous ρ₀ ∧ ∀ V ∈ nhds (1 : O), ∃ i₀, ∀ i, i₀ ≤ i → ∀ g, ρ (φ i) g * (ρ₀ g)⁻¹ ∈ V
def AuxiliaryStatementFive : Prop := ∀ (O : Type) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O] (R : Finset O) (o : ℕ → O) (o₀ : O),
  (∀ i, ∃ r ∈ R, IsConj r (o i)) → Filter.Tendsto o Filter.atTop (nhds o₀) →
    ∀ V ∈ nhds (1 : O), ∃ i₀, ∀ i, i₀ ≤ i → ∃ γ ∈ V, o i = γ⁻¹ * o₀ * γ
def ExtensionFrame : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (O : Type) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O]
    (ev : A →* MulAut F) (pr : A →* O), IsContinuousOuterAutGroup l ev pr → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (Fr : G → ℕ → Prop), CharactersDeterminedByWeight l Fr → DenseFrobeniusPowers.RelationHasDensePrimePowers Fr → ∀ ρ : G →* O, Continuous ρ → (∀ g p, Fr g p → OuterClassLiftCondition l ev pr (ρ g) p) →
  ∀ E : Subgroup (G × A), (∀ z, z ∈ E ↔ pr z.2 = ρ z.1) → IsFrobeniusFrame l (ev.comp ((MonoidHom.snd G A).comp E.subtype)) fun e p => Fr e.1.1 p
def ExtensionOuterMapOf : Prop := GenusOneMatchingNumberField → ExtensionOuterMap
def FiniteFrobeniusClassesReduction : Prop := FrameAutomorphismProperty → PresentationGenusEqGenus → FiniteCurvesOfGenus → FiniteFrobeniusClasses
def FiniteLiftsHermiteReduction : Prop := HermiteOpenSubgroupForIndexBound → FiniteLiftsHermite
def ExtensionFrameOf : Prop := FrobeniusActionClosureProperties → PolynomialKillsAdditiveMaps → PadicLogProperties → ExtensionFrame
def Out0Of : Prop := OuterActionFinitenessCore → Fin1UpAt 0 → OuterActionsFiniteNoCusps


end OuterAction₂
end G
end PadicSections
