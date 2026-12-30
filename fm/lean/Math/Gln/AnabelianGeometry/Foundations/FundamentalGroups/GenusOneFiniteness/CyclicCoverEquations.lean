import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.CyclicCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B HR GenusZeroSpecialisation MultiplicityOne₂ Fin1
attribute [local instance] HR.isTopologicalGroup_towerAutPairGroup
def CyclicCoverHypothesis : Prop :=
  ∀ (l n g₁ : ℕ), l.Prime → 3 ≤ n → 2 * (g₁ : ℤ) - 2 = ((l : ℤ) - 1) * n - 2 * l →
  ∀ (K : Type) [Field K] [NumberField K] (a : Fin n → Option (HE.Cl K)), PtNorm a → Fixed a →
  ∀ m : Fin n → ℕ, (∀ i, ¬ l ∣ m i) → l ∣ ∑ i, m i →
    ∃ (y : MarkedLineTower l a) (E₁ : Subgroup (TowerAutPairGroup l a)), y ^ l = ∏ i, ((a i).elim 1 fun x => tM l a - cM l a x) ^ m i ∧
      (∀ e, e ∈ E₁ ↔ e.1.2 y = y) ∧ IsOpen (E₁ : Set (TowerAutPairGroup l a)) ∧
      ∃ (c₁ : Fin n → ((towerPairProj l a).comp E₁.subtype).ker) (S : Set (ValuationSubring K)), S.Finite ∧ Fin0.ContainsPlacesOverPrime l S ∧
        GenusFrobeniusHypotheses l g₁ S ((towerPairProj l a).comp E₁.subtype) c₁

def HypothesisPassesToFilling : Prop :=
  ∀ (l n m g₀ : ℕ), l.Prime → 2 < 2 * g₀ + m → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), GenusFrobeniusHypotheses l g₀ S π c → ∀ σ : Fin m → Fin n, Function.Injective σ →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
    (_ : TotallyDisconnectedSpace E') (q : E →* E') (π' : E' →* HE.GK K) (c' : Fin m → π'.ker),
    Function.Surjective q ∧ π'.comp q = π ∧ (∀ j, (c' j : E') = q (c (σ j))) ∧ GenusFrobeniusHypotheses l g₀ S π' c'

def CyclicCoverHypothesisOf : Prop := PuncturedLineHypothesis → KummerRootFixer → HypothesisPassesToLayer → CyclicCoverHypothesis
def HypothesisPassesToFillingOf : Prop := HermiteFrobeniusOpenSubgroup → GenusOneMatchingNumberField → FillingAnyGenus → HypothesisPassesToFilling

end G
end PadicSections
