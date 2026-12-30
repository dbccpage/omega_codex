import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Witnesses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B HR GenusZeroSpecialisation MultiplicityOne₂ Fin1
attribute [local instance] HR.isTopologicalGroup_towerAutPairGroup
def Fin1.IsOpenSurjectingSubgroup (l : ℕ) {n : ℕ} {G E : Type} [Group G] [Group E] [TopologicalSpace E] (π : E →* G) (c : Fin n → π.ker)
    (E₁ : Subgroup E) : Prop :=
  IsOpen (E₁ : Set E) ∧ (∀ e, ∃ f ∈ π.ker, f * e ∈ E₁) ∧ (E₁.subgroupOf π.ker).Normal ∧
    (E₁.subgroupOf π.ker).index = l ∧ ∀ i, (c i : E) ∉ E₁
def RamifiedLayerGenus : Prop :=
  ∀ (l n g : ℕ), l.Prime → ∀ (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L),
    Function.Injective lab → Set.range lab = S → twHypS S → IsGenus C.k C.L (g : ℤ) →
  ∀ H : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S), IsOpen (H : Set (towerGaloisGroup₂ C.k C.L C.A l S)) → H.Normal → H.index = l →
    (∀ i, ∃ W : towerPlace C.k C.L C.A l S, CurveTraceFormula.lies W (lab i) ∧ ¬ twStab W ≤ H) →
    letI := layerConstantAlgebra H
    (∀ i, ∃! V : HPlace C.k (towerLayerField H), V.1.comap (algebraMap C.L (towerLayerField H)) = (lab i).1) ∧
    ∃ g₁ : ℕ, IsGenus C.k (towerLayerField H) (g₁ : ℤ) ∧ 2 * (g₁ : ℤ) - 2 = l * (2 * (g : ℤ) - 2) + ((l : ℤ) - 1) * n
def RamifiedLayerTower : Prop :=
  ∀ (l n g : ℕ), l.Prime → ∀ (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), Function.Injective lab → Set.range lab = S → twHypS S →
    IsGenus C.k C.L (g : ℤ) → twFrob Q ph → (∀ i, CurveTraceFormula.phFix ph (lab i)) →
  ∀ H : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S), IsOpen (H : Set (towerGaloisGroup₂ C.k C.L C.A l S)) → H.Normal → H.index = l →
    (∀ σ σ', twIsConj ph σ σ' → (σ ∈ H ↔ σ' ∈ H)) → ∀ W : Fin n → towerPlace C.k C.L C.A l S,
    (∀ i, CurveTraceFormula.lies (W i) (lab i) ∧ ¬ twStab (W i) ≤ H) →
  ∃ (C₁ : Cv l) (lab₁ : Fin n → HPlace C₁.k C₁.L) (φ : towerGaloisGroup₂ C₁.k C₁.L C₁.A l (Set.range lab₁) ≃ₜ* H)
    (ph₁ : twT C₁.k C₁.L C₁.A l (Set.range lab₁) ≃+* twT C₁.k C₁.L C₁.A l (Set.range lab₁)) (g₁ : ℕ),
    Function.Injective lab₁ ∧ twHypS (Set.range lab₁) ∧ twFrob Q ph₁ ∧ (∀ i, CurveTraceFormula.phFix ph₁ (lab₁ i)) ∧
    IsGenus C₁.k C₁.L (g₁ : ℤ) ∧ 2 * (g₁ : ℤ) - 2 = l * (2 * (g : ℤ) - 2) + ((l : ℤ) - 1) * n ∧
    (∀ i, ∃ W₁ : towerPlace C₁.k C₁.L C₁.A l (Set.range lab₁), CurveTraceFormula.lies W₁ (lab₁ i) ∧
      ∀ σ, σ ∈ twStab W₁ ↔ (φ σ : towerGaloisGroup₂ C.k C.L C.A l S) ∈ twStab (W i)) ∧
    ∀ σ σ', twIsConj ph₁ σ σ' → twIsConj ph (φ σ : towerGaloisGroup₂ C.k C.L C.A l S) (φ σ' : towerGaloisGroup₂ C.k C.L C.A l S)
def WitnessPassesToLayer : Prop :=
  ∀ (l n g g₁ : ℕ), l.Prime → 2 * (g₁ : ℤ) - 2 = l * (2 * (g : ℤ) - 2) + ((l : ℤ) - 1) * n →
  ∀ (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G) (c : Fin n → π.ker)
    (E₁ : Subgroup E), IsOpenSurjectingSubgroup l π c E₁ → ∀ c₁ : Fin n → (π.comp E₁.subtype).ker, (∀ i, ((c₁ i : E₁) : E) = (c i : E) ^ l) →
  ∀ (C : Cv l) S lab Q al ph (e : E₁), IsGenus C.k C.L (g : ℤ) → FrobeniusMarkingWitness π c C S lab Q al ph (e : E) →
    ∃ (C₁ : Cv l) (lab₁ : Fin n → HPlace C₁.k C₁.L) (al₁ : _) (ph₁ : _), IsGenus C₁.k C₁.L (g₁ : ℤ) ∧
      FrobeniusMarkingWitness (π.comp E₁.subtype) c₁ C₁ (Set.range lab₁) lab₁ Q al₁ ph₁ e
def InertiaLeOpenSubgroupOffFiniteSet : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (U : Subgroup (HE.GK K)), IsOpen (U : Set (HE.GK K)) →
    ∃ S : Set (ValuationSubring K), S.Finite ∧
      ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g, HE.InertAt g u → g ∈ U
def HypothesisPassesToLayer : Prop :=
  ∀ (l n g g₁ : ℕ), l.Prime → 1 ≤ n → 2 * (g₁ : ℤ) - 2 = l * (2 * (g : ℤ) - 2) + ((l : ℤ) - 1) * n →
  ∀ (K : Type) [Field K] [NumberField K] (S₀ : Set (ValuationSubring K)), S₀.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (π : E →* HE.GK K)
    (c : Fin n → π.ker), GenusFrobeniusHypotheses l g S₀ π c → ∀ E₁ : Subgroup E, IsOpenSurjectingSubgroup l π c E₁ →
  ∃ (S : Set (ValuationSubring K)) (c₁ : Fin n → (π.comp E₁.subtype).ker), S.Finite ∧ S₀ ⊆ S ∧
    (∀ i, ((c₁ i : E₁) : E) = (c i : E) ^ l) ∧ GenusFrobeniusHypotheses l g₁ S (π.comp E₁.subtype) c₁
def PuncturedLineHypothesis : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (a : Fin n → Option (HE.Cl K)), PtNorm a → Fixed a →
    ∃ (c : Fin n → (towerPairProj l a).ker) (S : Set (ValuationSubring K)), CuspsGenerateInertia l a c ∧ S.Finite ∧
      Fin0.ContainsPlacesOverPrime l S ∧ GenusFrobeniusHypotheses l 0 S (towerPairProj l a) c
def KummerRootFixer : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (a : Fin n → Option (HE.Cl K)), PtNorm a → Fixed a →
  ∀ m : Fin n → ℕ, (∀ i, ¬ l ∣ m i) → l ∣ ∑ i, m i →
    ∃ (y : MarkedLineTower l a) (E₁ : Subgroup (TowerAutPairGroup l a)), y ^ l = ∏ i, ((a i).elim 1 fun x => tM l a - cM l a x) ^ m i ∧
      (∀ e, e ∈ E₁ ↔ e.1.2 y = y) ∧ ∀ c, CuspsGenerateInertia l a c → IsOpenSurjectingSubgroup l (towerPairProj l a) c E₁
def Fin1InstL : Prop :=
  ∀ (l n g₁ : ℕ), l.Prime → 3 ≤ n → (l = 2 → Even n) → 2 * (g₁ : ℤ) - 2 = ((l : ℤ) - 1) * n - 2 * l →
  ∀ (K : Type) [Field K] [NumberField K], ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
    (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (c : Fin n → π.ker)
    (S : Set (ValuationSubring K)), S.Finite ∧ Fin0.ContainsPlacesOverPrime l S ∧ GenusFrobeniusHypotheses l g₁ S π c
def RamifiedLayerTowerOf : Prop := RamifiedLayerGenus → RamifiedLayerTower
def WitnessPassesToLayerOf : Prop := TowerBasicProperties → RamifiedLayerTower → WitnessPassesToLayer
def HypothesisPassesToLayerOf : Prop := WitnessBasicProperties → KernelCentreTrivial → InertiaLeOpenSubgroupOffFiniteSet → WitnessPassesToLayer → HypothesisPassesToLayer
def Fin1InstLOf : Prop := PuncturedLineHypothesis → KummerRootFixer → HypothesisPassesToLayer → Fin1InstL


end G
end PadicSections
