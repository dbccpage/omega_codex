import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂

def Fin1.GenusFrobeniusHypotheses (l g₀ : ℕ) {n : ℕ} {K : Type} [Field K] (S : Set (ValuationSubring K)) {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ HR.InertiaInnerOutside π S ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∃ g, HE.FrobAt g u ∧
    ∃ (C : Cv l) (lab : Fin n → HPlace C.k C.L) (al : _) (ph : _) (e : E), π e = g ∧ IsGenus C.k C.L (g₀ : ℤ) ∧
      FrobeniusMarkingWitness π c C (Set.range lab) lab (GenusZeroNumberField.nrm u) al ph e

def Fin1.IsDegreeOneFrobeniusOffS {K : Type} [Field K] (S : Set (ValuationSubring K)) (g : HE.GK K) : Prop :=
  ∃ (p : ℕ) (u : ValuationSubring (HE.Cl K)), p.Prime ∧ u ≠ ⊤ ∧ HE.below u ∉ S ∧ HE.Fr p g u 1

open Fin1

def GenusOneFiniteness : Prop :=
  ∀ (l n : ℕ), l.Prime → 1 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
    Fin0.ContainsPlacesOverPrime l S → ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker), (∀ i, GenusFrobeniusHypotheses l 1 S (π i) (c i)) →
  ∃ i j, i ≠ j ∧ ∃ ga, PreservesCuspGroups (π i) (π j) (c i) (c j) ga ∧
    ∃ Ps : E i ≃ₜ* E j, (∀ e, π j (Ps e) = π i e) ∧ ∀ x : (π i).ker, (Ps x : E j) = ga x

def GenusOneMatchedSubsequence : Prop :=
  ∀ (l n : ℕ), l.Prime → 1 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
    Fin0.ContainsPlacesOverPrime l S → ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker), (∀ i, GenusFrobeniusHypotheses l 1 S (π i) (c i)) →
  ∃ (H : Subgroup (HE.GK K)) (φ : ℕ → ℕ), IsOpen (H : Set (HE.GK K)) ∧ StrictMono φ ∧ ∀ i, ∀ g ∈ H, IsDegreeOneFrobeniusOffS S g →
    ∃ be, PreservesCuspGroups (π (φ 0)) (π (φ i)) (c (φ 0)) (c (φ i)) be ∧ MatchesOuterAction (π (φ 0)) (π (φ i)) be g

def MultiplicityOneOpenSubgroup (n : ℕ) : Prop :=
  ∀ (l g₀ : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker), (∀ i, GenusFrobeniusHypotheses l g₀ S (π i) (c i)) → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
    (∀ i, ∀ g ∈ H, IsDegreeOneFrobeniusOffS S g → ∃ be, PreservesCuspGroups (π 0) (π i) (c 0) (c i) be ∧ MatchesOuterAction (π 0) (π i) be g) →
  ∃ W : Subgroup (HE.GK K), W.Normal ∧ IsOpen (W : Set (HE.GK K)) ∧
    ∀ i, ∃ ga, PreservesCuspGroups (π 0) (π i) (c 0) (c i) ga ∧ ∀ g ∈ W, MatchesOuterAction (π 0) (π i) ga g

def Fin1UpAt (n : ℕ) : Prop :=
  ∀ (l g₀ : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker), (∀ i, GenusFrobeniusHypotheses l g₀ S (π i) (c i)) → ∀ W : Subgroup (HE.GK K), W.Normal → IsOpen (W : Set (HE.GK K)) →
    (∀ i, ∃ ga, PreservesCuspGroups (π 0) (π i) (c 0) (c i) ga ∧ ∀ g ∈ W, MatchesOuterAction (π 0) (π i) ga g) →
  ∃ i j, i ≠ j ∧ ∃ ga, PreservesCuspGroups (π i) (π j) (c i) (c j) ga ∧ ∀ g, MatchesOuterAction (π i) (π j) ga g

def MultiplicityOneOpenSubgroupOf : Prop := HermiteFrobeniusOpenSubgroup → ∀ n, MultiplicityOneAt n → MultiplicityOneOpenSubgroup n
def Fin1UpOf : Prop := CurveSolutionUniqueness.InnerFormTowerIsomorphism → HermiteFrobeniusOpenSubgroup → FrattiniRigidity → ∀ n, 1 ≤ n → Fin1UpAt n
def Fin1Of : Prop := GenusOneMatchedSubsequence → (∀ n, 1 ≤ n → MultiplicityOneOpenSubgroup n ∧ Fin1UpAt n) → GenusOneFiniteness

end G
end PadicSections
