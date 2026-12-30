import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂ Fin1

def MatchedEverywhereOfDegreeOne (n : ℕ) : Prop :=
  ∀ (l g₀ : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker), (∀ i, GenusFrobeniusHypotheses l g₀ S (π i) (c i)) →
    (∀ i, ∀ g, IsDegreeOneFrobeniusOffS S g → ∃ be, PreservesCuspGroups (π 0) (π i) (c 0) (c i) be ∧ MatchesOuterAction (π 0) (π i) be g) →
  ∃ i j, i ≠ j ∧ ∃ ga, PreservesCuspGroups (π i) (π j) (c i) (c j) ga ∧ ∀ g, MatchesOuterAction (π i) (π j) ga g

end G
end PadicSections
