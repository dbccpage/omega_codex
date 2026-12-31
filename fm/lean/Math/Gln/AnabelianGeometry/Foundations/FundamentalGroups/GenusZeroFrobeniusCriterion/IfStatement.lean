import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroFrobeniusCriterion

open B HR GenusZeroSpecialisation

variable {K : Type} [Field K]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def FrO (l : ℕ) {n : ℕ} (hn : 3 ≤ n) (π : E →* HE.GK K) (c : Fin n → π.ker) (ze : ℕ → HE.Cl K)
    (u : ValuationSubring (HE.Cl K)) (b : Fin n → Option (ClosureResidueField u)) : Prop :=
  PtNorm b ∧ (∀ i, Option.map (fun x => x ^ GenusZeroNumberField.nrm u) (b i) = b i) ∧
  ∃ al : MarkedLineGaloisGroup l b ≃ₜ* π.ker, Mark π.ker c l b al ∧
    (∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS b),
      Over l b (b ⟨0, by omega⟩) Wb ∧ ∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (resOr u (ze m)) Wb (al.symm (c ⟨0, by omega⟩))) ∧
    ∃ g : HE.GK K, HE.FrobAt g u ∧ ∃ e : E, π e = g ∧
      ∃ ph : MarkedLineTower l b ≃+* MarkedLineTower l b, FixesLineCoordinate l b ph ∧ ActsAsPowOnConstants l b (GenusZeroNumberField.nrm u) ph ∧ Rel π.ker l b ph al e

end GenusZeroFrobeniusCriterion

def FrobeniusCriterionSufficiency : Prop :=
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
    ∃ (b b' : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u)), GenusZeroFrobeniusCriterion.FrO l hn π c ze u b ∧ GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u b' ∧
      ∃ σ : GenusZeroSpecialisation.ClosureResidueField u ≃+* GenusZeroSpecialisation.ClosureResidueField u, (∀ m, σ (GenusZeroSpecialisation.resOr u (ze m)) = GenusZeroSpecialisation.resOr u (ze m)) ∧
        ∀ i, b' i = Option.map σ (b i)) →
  ∃ Ps : E ≃ₜ* E', (∀ e, π' (Ps e) = π e) ∧
    (∃ f : π'.ker, Ps (c ⟨0, by omega⟩ : E) = f * c' ⟨0, by omega⟩ * f⁻¹) ∧
    ∀ i, ∃ f : π'.ker, (fun x : π.ker => Ps (x : E)) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) =
      (fun x : π'.ker => (f : E') * x * (f : E')⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure π'.ker c' i : Set π'.ker)


def Fr0HypL : Prop :=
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
    ∃ (b b' : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u)), GenusZeroFrobeniusCriterion.FrO l hn π c ze u b ∧ GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u b' ∧
      ∃ σ : GenusZeroSpecialisation.ClosureResidueField u ≃+* GenusZeroSpecialisation.ClosureResidueField u, (∀ m, σ (GenusZeroSpecialisation.resOr u (ze m)) = GenusZeroSpecialisation.resOr u (ze m)) ∧
        ∀ i, b' i = Option.map σ (b i)) →
  GenusZeroNumberField.Hyp l π π' c c' S

def Fr0GlueL : Prop := Nf0Each → Nf0Off → Fr0HypL → FrobeniusCriterionSufficiency

end G
end PadicSections
