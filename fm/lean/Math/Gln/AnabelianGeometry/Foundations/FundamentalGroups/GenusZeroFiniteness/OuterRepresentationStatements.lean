import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import Gln.AnabelianGeometry.Foundations.Statements.Sections.HyperbolicCurves

noncomputable section

namespace PadicSections
namespace G
namespace Fin0

open B HR GenusZeroSpecialisation

attribute [local instance] HR.isTopologicalGroup_towerAutPairGroup

variable {K : Type} [Field K]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def HasNormalisedPointAtPlace (l : ℕ) (π : E →* HE.GK K) (c : Fin 3 → π.ker) (sec : HE.GK K →* E)
    (u : ValuationSubring (HE.Cl K)) (b : Fin 3 → Option (ClosureResidueField u)) (x : Option (ClosureResidueField u)) : Prop :=
  PtNorm b ∧ ∃ al : MarkedLineGaloisGroup l b ≃ₜ* π.ker, Mark π.ker c l b al ∧
    ∃ g : HE.GK K, HE.FrobAt g u ∧ ∃ ph : MarkedLineTower l b ≃+* MarkedLineTower l b, FixesLineCoordinate l b ph ∧ ActsAsPowOnConstants l b (GenusZeroNumberField.nrm u) ph ∧
      Rel π.ker l b ph al (sec g) ∧
      ∃ W : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS b),
        ¬ twOverSet (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (ptS b) _ W.1 ∧ Over l b x W ∧ ∀ y, ph y ∈ W.1 ↔ y ∈ W.1

def first3 {α : Type} {n : ℕ} (hn : 3 ≤ n) (b : Fin n → α) : Fin 3 → α := fun i => b (Fin.castLE hn i)

end Fin0

def TripodProjectionCusps : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
    Continuous (Fin0.Tpi K l) ∧ Function.Surjective (Fin0.Tpi K l) ∧
    ∃ c0 : Fin 3 → (Fin0.Tpi K l).ker, GenusZeroNumberField.Keeps (Fin0.Tpi K l) c0 ∧
    ∃ S0 : Set (ValuationSubring K), S0.Finite ∧ HR.InertiaInnerOutside (Fin0.Tpi K l) S0 ∧
      ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S0 →
        ∃ b : Fin 3 → Option (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l le_rfl (Fin0.Tpi K l) c0 ze u b

def ExtraCuspGivesSection : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n) (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K),
    GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze → ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ c : Fin n → π.ker, GenusZeroNumberField.Keeps π c → HR.InertiaInnerOutside π S →
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
      ∃ b : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l hn π c ze u b) →
  ∀ c0 : Fin 3 → (Fin0.Tpi K l).ker, GenusZeroNumberField.Keeps (Fin0.Tpi K l) c0 → HR.InertiaInnerOutside (Fin0.Tpi K l) S →
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
      ∃ b : Fin 3 → Option (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l le_rfl (Fin0.Tpi K l) c0 ze u b) →
  ∀ j : Fin n, 3 ≤ j.1 → ∃ s : HE.GK K →* Fin0.TripodPairGroup K l, Continuous s ∧ (∀ g, Fin0.Tpi K l (s g) = g) ∧
    SecGH.UnrSec (Fin0.Tpi K l) S s ∧
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ b : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u),
      GenusZeroFrobeniusCriterion.FrO l hn π c ze u b → Fin0.HasNormalisedPointAtPlace l (Fin0.Tpi K l) c0 s u (Fin0.first3 hn b) (b j)

def RamseyRelatedTerms : Prop :=
  ∀ (m : ℕ) (R : Fin m → ℕ → ℕ → Prop), (∀ k i j, R k i j → R k j i) →
    (∀ k i j j', R k i j → R k j j' → R k i j') →
    (∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ i j, i ≠ j ∧ R k (φ i) (φ j)) →
    ∃ i j, i ≠ j ∧ ∀ k, R k i j

def ConjugateSectionsSamePoint : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ c : Fin 3 → π.ker, GenusZeroNumberField.Keeps π c → ∀ s s' : HE.GK K →* E, Continuous s → Continuous s' →
    (∀ g, π (s g) = g) → (∀ g, π (s' g) = g) → (∃ f ∈ π.ker, ∀ g, s' g = f * s g * f⁻¹) →
  ∀ (u : ValuationSubring (HE.Cl K)) (b b' : Fin 3 → Option (GenusZeroSpecialisation.ClosureResidueField u)) (x x' : Option (GenusZeroSpecialisation.ClosureResidueField u)),
    (l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0 → (∀ i, HE.InertAt i u → ∀ f ∈ π.ker, s i * f = f * s i) →
    Fin0.HasNormalisedPointAtPlace l π c s u b x → Fin0.HasNormalisedPointAtPlace l π c s' u b' x' → (GenusZeroNumberField.nrm u).Prime → x = x'

def IsoOfEqualPointsPrimeNorm : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n), ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* HE.GK K) (π' : E' →* HE.GK K), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker), GenusZeroNumberField.Keeps π c → GenusZeroNumberField.Keeps π' c' →
  ∀ (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → HR.InertiaInnerOutside π S → HR.InertiaInnerOutside π' S →
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ((l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) ∧
    (∃ b, GenusZeroFrobeniusCriterion.FrO l hn π c ze u b) ∧ ∃ b', GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u b') →
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → (GenusZeroNumberField.nrm u).Prime →
    ∃ b, GenusZeroFrobeniusCriterion.FrO l hn π c ze u b ∧ GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u b) →
  GenusZeroFrobeniusCriterion.Out hn π π' c c'

end G
end PadicSections
