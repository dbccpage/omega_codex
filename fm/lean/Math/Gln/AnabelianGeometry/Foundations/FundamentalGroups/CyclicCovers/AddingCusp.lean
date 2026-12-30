import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.UnramifiedSection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.FillingQuotients
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.FrobeniusMatchedFinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsDescent
import Gln.AnabelianGeometry.Foundations.Statements.Sections.PointedIsomorphism

noncomputable section
namespace PadicSections
namespace G
namespace Kal
open B HR MultiplicityOne₂ Fin1 FinH

def FinitenessForCurvesWithProperty (l g₀ n : ℕ) (P : Cv l → Prop) (K : Type) [Field K] (S : Set (ValuationSubring K)) : Prop :=
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker), (∀ i, Continuous (π i) ∧ Function.Surjective (π i) ∧ InertiaInnerOutside (π i) S ∧
      ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∃ g, HE.FrobAt g u ∧ ∃ (C : Cv l) (lab : Fin n → HPlace C.k C.L)
        (al : _) (ph : _) (e : E i), π i e = g ∧ IsGenus C.k C.L (g₀ : ℤ) ∧ P C ∧ FrobeniusMarkingWitness (π i) (c i) C (Set.range lab) lab (GenusZeroNumberField.nrm u) al ph e) →
  ∃ i j, i ≠ j ∧ ∃ ga, PreservesCuspGroups (π i) (π j) (c i) (c j) ga ∧
    ∃ Ps : E i ≃ₜ* E j, (∀ e, π j (Ps e) = π i e) ∧ ∀ x : (π i).ker, (Ps x : E j) = ga x
def AddingOneCusp : Prop := ∀ (l g₀ n : ℕ) [Fact l.Prime], 5 ≤ l → 2 < 2 * g₀ + n → ∀ (P : Cv l → Prop) (K : Type) [Field K] [NumberField K]
  (S : Set (ValuationSubring K)), S.Finite → FinitenessForCurvesWithProperty l g₀ n P K S → FinitenessForCurvesWithProperty l g₀ (n + 1) P K S
def CyclicCoversOfLine : Prop := ∀ (l g₀ n : ℕ) [Fact l.Prime], 5 ≤ l → 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)),
  S.Finite → Fin0.ContainsPlacesOverPrime l S → FinitenessForCurvesWithProperty l g₀ n (fun C => ∃ io, IsCyclicCoverOfGenusZero C (Fin.elim0 : Fin 0 → _) io) K S
def StepOf : Prop := UnramifiedSectionTheorem → TowerIsoOfFixedPlaces → FrattiniRigidityAnyCusps → TowerMapIsMatch → (∀ n, 1 ≤ n → MatchedEverywhereOfDegreeOne n) → AddingOneCusp
def CycOf : Prop := CyclicCoverFiniteness → AddingOneCusp → CyclicCoversOfLine

end Kal
end G
end PadicSections
