import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs

noncomputable section

namespace PadicSections.G.Kal

open B HR MultiplicityOne₂ FrattiniFrame Matrix

variable {K E : Type} [Field K] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
def IsUnramifiedSection (S : Set (ValuationSubring K)) (π : E →* HE.GK K) (s : HE.GK K →* E) : Prop :=
  Continuous s ∧ (∀ g, π (s g) = g) ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ i, HE.InertAt i u →
    ∀ x ∈ π.ker, s i * x = x * s i
def IsFrobeniusAtPoint {l : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (C : Cv l) (lab : Fin n → HPlace C.k C.L)
    (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* π.ker) (p : ℕ) (e : E) (y : HPlace C.k C.L) : Prop :=
  y ∉ Set.range lab ∧ ∃ ph W, FrobeniusMarkingWitness π c C (Set.range lab) lab p al ph e ∧ CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W
def SectionFrobeniusCondition (l : ℕ) (S : Set (ValuationSubring K)) (π : E →* HE.GK K) (c : Fin n → π.ker) (s : HE.GK K →* E) : Prop :=
  ∀ g p, DenseFrobeniusPowers.IsMarkedFrobenius S g p → ∃ (C : Cv l) (lab : _) (al : _) (y : _), IsFrobeniusAtPoint π c C lab al p (s g) y
def IsConjugateByKernel (π : E →* HE.GK K) (e e' : E) : Prop := ∃ f ∈ π.ker, e' = f * e * f⁻¹
def UnramifiedSectionTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ s : ℕ → HE.GK K →* E, (∀ i, IsUnramifiedSection S π (s i) ∧ SectionFrobeniusCondition l S π c (s i)) → ∃ i j, i ≠ j ∧ ∃ f ∈ π.ker, ∀ g, s j g = f * s i g * f⁻¹
def AuxiliaryStatementTwentyFive : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (K E : Type) [Field K] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* HE.GK K) (c : Fin n → π.ker) (C : Cv l) lab al p e y, IsFrobeniusAtPoint π c C lab al p e y → ∀ e', π e' = π e →
  ((∃ (C' : Cv l) (lab' : _) (al' : _) (y' : _), IsFrobeniusAtPoint π c C' lab' al' p e' y') → ∃ y', IsFrobeniusAtPoint π c C lab al p e' y') ∧
    (IsFrobeniusAtPoint π c C lab al p e' y → IsConjugateByKernel π e e')
def UnramifiedSectionLiftProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ s : ℕ → HE.GK K →* E, (∀ i, IsUnramifiedSection S π (s i) ∧ SectionFrobeniusCondition l S π c (s i)) → ∃ (φ : ℕ → ℕ) (s₀ : HE.GK K →* E), StrictMono φ ∧ IsUnramifiedSection S π s₀ ∧
    ∀ U : Subgroup E, IsOpen (U : Set E) → ∃ i₀, ∀ i, i₀ ≤ i → ∀ g, s (φ i) g * (s₀ g)⁻¹ ∈ U
def FrobeniusContactGivesOneClass : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π →
  ∀ s s' : HE.GK K →* E, IsUnramifiedSection S π s → SectionFrobeniusCondition l S π c s → IsUnramifiedSection S π s' → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
    (∀ g ∈ H, ∀ p, DenseFrobeniusPowers.IsMarkedFrobenius S g p → IsConjugateByKernel π (s g) (s' g)) → ∃ f ∈ π.ker, ∀ g, s' g = f * s g * f⁻¹

end PadicSections.G.Kal
