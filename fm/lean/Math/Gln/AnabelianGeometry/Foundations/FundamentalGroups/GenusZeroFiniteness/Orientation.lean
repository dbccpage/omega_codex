import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.DecompositionWithCusps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.SectionStatements

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def OrientedCuspsExist : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n), ∀ (K : Type) [Field K] [NumberField K],
  ∀ (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker),
    Continuous π → Function.Surjective π → GenusZeroNumberField.Keeps π c → HR.InertiaInnerOutside π S →
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → Fin0.FrAt l π c u) →
  ∃ c' : Fin n → π.ker, (∀ i, GenusZeroNumberField.KernelMarkedClosure π.ker c' i = GenusZeroNumberField.KernelMarkedClosure π.ker c i) ∧
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
      ∃ b : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l hn π c' ze u b

def ThreeCuspsIsoTripod : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 3 → π.ker),
    Continuous π → Function.Surjective π → GenusZeroNumberField.Keeps π c → HR.InertiaInnerOutside π S →
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → Fin0.FrAt l π c u) →
  ∀ c0 : Fin 3 → (Fin0.Tpi K l).ker, CuspsGenerateInertia l (GenusZeroFrobeniusCriterion.a3 K) c0 →
  ∃ Ps : E ≃ₜ* Fin0.TripodPairGroup K l, (∀ e, Fin0.Tpi K l (Ps e) = π e) ∧
    ∀ i, ∃ f : (Fin0.Tpi K l).ker,
      (fun x : π.ker => Ps (x : E)) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) =
        (fun x : (Fin0.Tpi K l).ker => (f : Fin0.TripodPairGroup K l) * x * (f : Fin0.TripodPairGroup K l)⁻¹) ''
          (GenusZeroNumberField.KernelMarkedClosure (Fin0.Tpi K l).ker c0 i : Set (Fin0.Tpi K l).ker)

def GenusZeroGroupFiniteness : Prop :=
  ∀ (l n : ℕ), l.Prime → 5 ≤ l → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker),
    (∀ i, Continuous (π i)) → (∀ i, Function.Surjective (π i)) → (∀ i, GenusZeroNumberField.Keeps (π i) (c i)) →
    (∀ i, HR.InertiaInnerOutside (π i) S) →
    (∀ i, ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → Fin0.FrAt l (π i) (c i) u) →
  ∃ i j, i ≠ j ∧ ∃ Ps : E i ≃ₜ* E j, (∀ e, π j (Ps e) = π i e) ∧
    ∀ m, ∃ f : (π j).ker, (fun x : (π i).ker => Ps (x : E i)) '' (GenusZeroNumberField.KernelMarkedClosure (π i).ker (c i) m : Set (π i).ker) =
      (fun x : (π j).ker => (f : E j) * x * (f : E j)⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure (π j).ker (c j) m : Set (π j).ker)

def GenusZeroFiniteAllPrimes : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker),
    (∀ i, Continuous (π i)) → (∀ i, Function.Surjective (π i)) → (∀ i, GenusZeroNumberField.Keeps (π i) (c i)) →
    (∀ i, HR.InertiaInnerOutside (π i) S) →
    (∀ i, ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → Fin0.FrAt l (π i) (c i) u) →
  ∃ i j, i ≠ j ∧ ∃ Ps : E i ≃ₜ* E j, (∀ e, π j (Ps e) = π i e) ∧
    ∀ m, ∃ f : (π j).ker, (fun x : (π i).ker => Ps (x : E i)) '' (GenusZeroNumberField.KernelMarkedClosure (π i).ker (c i) m : Set (π i).ker) =
      (fun x : (π j).ker => (f : E j) * x * (f : E j)⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure (π j).ker (c j) m : Set (π j).ker)

def UnorientedOfOrientedAllPrimes : Prop := OrientedCuspsExist → GenusZeroFiniteOrientedAllPrimes → GenusZeroFiniteAllPrimes

def UnorientedOfOriented : Prop := OrientedCuspsExist → GenusZeroFiniteOriented → GenusZeroGroupFiniteness

end G
end PadicSections
