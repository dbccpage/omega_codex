import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement
import Gln.AnabelianGeometry.Foundations.Statements.Sections.HyperbolicCurves
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Fin0

open B HR GenusZeroSpecialisation

variable {K : Type} [Field K]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def PtAt (l : ℕ) (π : E →* HE.GK K) (c : Fin 3 → π.ker) (sec : HE.GK K →* E)
    (u : ValuationSubring (HE.Cl K)) : Prop :=
  ∃ b : Fin 3 → Option (ClosureResidueField u), PtNorm b ∧ ∃ al : MarkedLineGaloisGroup l b ≃ₜ* π.ker, Mark π.ker c l b al ∧
    ∃ g : HE.GK K, HE.FrobAt g u ∧ ∃ ph : MarkedLineTower l b ≃+* MarkedLineTower l b, FixesLineCoordinate l b ph ∧ ActsAsPowOnConstants l b (GenusZeroNumberField.nrm u) ph ∧
      Rel π.ker l b ph al (sec g) ∧
      ∃ W : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS b),
        ¬ twOverSet (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (ptS b) _ W.1 ∧ ∀ x, ph x ∈ W.1 ↔ x ∈ W.1

def FrAt (l : ℕ) {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) :
    Prop :=
  ∃ b : Fin n → Option (ClosureResidueField u), PtNorm b ∧ (∀ i, Option.map (fun x => x ^ GenusZeroNumberField.nrm u) (b i) = b i) ∧
    ∃ al : MarkedLineGaloisGroup l b ≃ₜ* π.ker, Mark π.ker c l b al ∧ ∃ g : HE.GK K, HE.FrobAt g u ∧ ∃ e : E, π e = g ∧
      ∃ ph : MarkedLineTower l b ≃+* MarkedLineTower l b, FixesLineCoordinate l b ph ∧ ActsAsPowOnConstants l b (GenusZeroNumberField.nrm u) ph ∧ Rel π.ker l b ph al e

def Cnj (π : E →* HE.GK K) (s s' : HE.GK K →* E) : Prop :=
  ∃ f ∈ π.ker, ∀ g, s' g = f * s g * f⁻¹

end Fin0

def TripodSectionFiniteness : Prop :=
  ∀ (l : ℕ), l.Prime → 5 ≤ l → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin 3 → π.ker), GenusZeroNumberField.Keeps π c → ∀ (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S → HR.InertiaInnerOutside π S →
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    ∃ b : Fin 3 → Option (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l (by decide) π c ze u b) →
  ∀ sec : ℕ → (HE.GK K →* E), (∀ i, Continuous (sec i)) → (∀ i g, π (sec i g) = g) →
    (∀ i, SecGH.UnrSec π S (sec i)) →
    (∀ i, ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → Fin0.PtAt l π c (sec i) u) →
  ∃ i j, i ≠ j ∧ Fin0.Cnj π (sec i) (sec j)

def GenusZeroFiniteOriented : Prop :=
  ∀ (l n : ℕ), l.Prime → 5 ≤ l → ∀ (hn : 3 ≤ n), ∀ (K : Type) [Field K] [NumberField K],
  ∀ (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker),
    (∀ i, Continuous (π i)) → (∀ i, Function.Surjective (π i)) → (∀ i, GenusZeroNumberField.Keeps (π i) (c i)) →
    (∀ i, HR.InertiaInnerOutside (π i) S) →
    (∀ i, ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
      ∃ b : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l hn (π i) (c i) ze u b) →
  ∃ i j, i ≠ j ∧ GenusZeroFrobeniusCriterion.Out hn (π i) (π j) (c i) (c j)

end G
end PadicSections
