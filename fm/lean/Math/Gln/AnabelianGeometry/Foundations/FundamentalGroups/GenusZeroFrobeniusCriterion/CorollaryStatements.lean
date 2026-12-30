import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def GenusZeroFrobeniusCriterion.Out {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n) {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    (π : E →* HE.GK K) (π' : E' →* HE.GK K) (c : Fin n → π.ker) (c' : Fin n → π'.ker) : Prop :=
  ∃ Ps : E ≃ₜ* E', (∀ e, π' (Ps e) = π e) ∧
    (∃ f : π'.ker, Ps (c ⟨0, by omega⟩ : E) = f * c' ⟨0, by omega⟩ * f⁻¹) ∧
    ∀ i, ∃ f : π'.ker, (fun x : π.ker => Ps (x : E)) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) =
      (fun x : π'.ker => (f : E') * x * (f : E')⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure π'.ker c' i : Set π'.ker)

def Fr0Loc0 : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n) (K : Type) [Field K] [NumberField K]
    (a : Fin n → Option (HE.Cl K)), PtNorm a → Fixed a → ∀ ze : ℕ → HE.Cl K, IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* HE.GK K), Continuous π' → Function.Surjective π' →
  ∀ c' : Fin n → π'.ker, GenusZeroNumberField.Keeps π' c' →
  ∀ S : Set (ValuationSubring K), S.Finite → InertiaInnerOutside π' S →
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ((l : ClosureResidueField u) ≠ 0) ∧
    GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u (abar u a)) →
  ∃ c : Fin n → (towerPairProj l a).ker, CuspsGenerateInertia l a c ∧ GenusZeroSpecialisation.Canon0 l hn a ze c ∧
    GenusZeroFrobeniusCriterion.Out hn (towerPairProj l a) π' c c'

def Fr0Inst : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n) (K : Type) [Field K] [NumberField K]
    (a : Fin n → Option (HE.Cl K)), PtNorm a → Fixed a → ∀ ze : ℕ → HE.Cl K, IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ c : Fin n → (towerPairProj l a).ker, CuspsGenerateInertia l a c → GenusZeroSpecialisation.Canon0 l hn a ze c →
  ∃ S : Set (ValuationSubring K), S.Finite ∧ InertiaInnerOutside (towerPairProj l a) S ∧
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ((l : ClosureResidueField u) ≠ 0) ∧
      GenusZeroFrobeniusCriterion.FrO l hn (towerPairProj l a) c ze u (abar u a)

def ThreePointGroupUniqueness : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* HE.GK K) (π' : E' →* HE.GK K), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' →
  ∀ (c : Fin 3 → π.ker) (c' : Fin 3 → π'.ker), GenusZeroNumberField.Keeps π c → GenusZeroNumberField.Keeps π' c' →
  ∀ (ze : ℕ → HE.Cl K), IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → InertiaInnerOutside π S → InertiaInnerOutside π' S →
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ((l : ClosureResidueField u) ≠ 0) ∧
    (∃ b, GenusZeroFrobeniusCriterion.FrO l le_rfl π c ze u b) ∧ ∃ b', GenusZeroFrobeniusCriterion.FrO l le_rfl π' c' ze u b') →
  GenusZeroFrobeniusCriterion.Out le_rfl π π' c c'

def ExistsCompatiblePrimitiveRoots : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K], ∃ ze : ℕ → HE.Cl K, IsCompatiblePrimitiveRootsOfUnity l ze

end G
end PadicSections
