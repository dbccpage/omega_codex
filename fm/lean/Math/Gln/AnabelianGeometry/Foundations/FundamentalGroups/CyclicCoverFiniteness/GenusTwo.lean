import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.CurveGroupInLine
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.CyclicCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.CyclicCoverEquations

namespace PadicSections.G
open B HR MultiplicityOne₂ Fin1 FinH FrattiniFrame

def FinHInstG2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
    (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (S : Set (ValuationSubring K)),
    S.Finite ∧ Fin0.ContainsPlacesOverPrime 2 S ∧ GenusFrobeniusHypotheses 2 2 S π (Fin.elim0 : Fin 0 → _)
def GenusTwoInstanceReduction : Prop := Fin1InstL → HypothesisPassesToFilling → FinHInstG2
def LineLayerHasOrderPrimeMap : Prop :=
  ∀ (l n g : ℕ), l.Prime → ∀ (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), Function.Injective lab → Set.range lab = S → twHypS S →
    IsGenus C.k C.L (g : ℤ) → twFrob Q ph → (∀ i, CurveTraceFormula.phFix ph (lab i)) →
  ∀ H : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S), IsOpen (H : Set (towerGaloisGroup₂ C.k C.L C.A l S)) → H.Normal → H.index = l →
    (∀ σ σ', twIsConj ph σ σ' → (σ ∈ H ↔ σ' ∈ H)) → ∀ W : Fin n → towerPlace C.k C.L C.A l S,
    (∀ i, CurveTraceFormula.lies (W i) (lab i) ∧ ¬ twStab (W i) ≤ H) →
  ∃ (C₁ : Cv l) (lab₁ : Fin n → HPlace C₁.k C₁.L) (φ : towerGaloisGroup₂ C₁.k C₁.L C₁.A l (Set.range lab₁) ≃ₜ* H)
    (ph₁ : twT C₁.k C₁.L C₁.A l (Set.range lab₁) ≃+* twT C₁.k C₁.L C₁.A l (Set.range lab₁)) (g₁ : ℕ),
    Function.Injective lab₁ ∧ twHypS (Set.range lab₁) ∧ twFrob Q ph₁ ∧ (∀ i, CurveTraceFormula.phFix ph₁ (lab₁ i)) ∧
    IsGenus C₁.k C₁.L (g₁ : ℤ) ∧ (g = 0 → ∃ io, IsCyclicCoverOfGenusZero C₁ (Fin.elim0 : Fin 0 → _) io) ∧
    2 * (g₁ : ℤ) - 2 = l * (2 * (g : ℤ) - 2) + ((l : ℤ) - 1) * n ∧
    (∀ i, ∃ W₁ : towerPlace C₁.k C₁.L C₁.A l (Set.range lab₁), CurveTraceFormula.lies W₁ (lab₁ i) ∧
      ∀ σ, σ ∈ twStab W₁ ↔ (φ σ : towerGaloisGroup₂ C.k C.L C.A l S) ∈ twStab (W i)) ∧
    ∀ σ σ', twIsConj ph₁ σ σ' → twIsConj ph (φ σ : towerGaloisGroup₂ C.k C.L C.A l S) (φ σ' : towerGaloisGroup₂ C.k C.L C.A l S)
def RiemannHurwitzLayerStatement : Prop :=
  ∀ (l n g g₁ : ℕ), l.Prime → 2 * (g₁ : ℤ) - 2 = l * (2 * (g : ℤ) - 2) + ((l : ℤ) - 1) * n →
  ∀ (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G) (c : Fin n → π.ker)
    (E₁ : Subgroup E), IsOpenSurjectingSubgroup l π c E₁ → ∀ c₁ : Fin n → (π.comp E₁.subtype).ker, (∀ i, ((c₁ i : E₁) : E) = (c i : E) ^ l) →
  ∀ (C : Cv l) S lab Q al ph (e : E₁), IsGenus C.k C.L (g : ℤ) → FrobeniusMarkingWitness π c C S lab Q al ph (e : E) →
    ∃ (C₁ : Cv l) (lab₁ : Fin n → HPlace C₁.k C₁.L) (al₁ : _) (ph₁ : _), IsGenus C₁.k C₁.L (g₁ : ℤ) ∧
      (g = 0 → ∃ io, IsCyclicCoverOfGenusZero C₁ (Fin.elim0 : Fin 0 → _) io) ∧
      FrobeniusMarkingWitness (π.comp E₁.subtype) c₁ C₁ (Set.range lab₁) lab₁ Q al₁ ph₁ e
def FinH.HyD (l g₀ : ℕ) {n : ℕ} {K : Type} [Field K] (S : Set (ValuationSubring K)) {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ InertiaInnerOutside π S ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    ∃ g, HE.FrobAt g u ∧ ∃ (C : Cv l) (lab : Fin n → HPlace C.k C.L) (al : _) (ph : _) (e : E), π e = g ∧
      IsGenus C.k C.L (g₀ : ℤ) ∧ FrobeniusMarkingWitness π c C (Set.range lab) lab (GenusZeroNumberField.nrm u) al ph e ∧ ∃ io, IsCyclicCoverOfGenusZero C (Fin.elim0 : Fin 0 → _) io
def HypothesisForLayerOfLine : Prop :=
  ∀ (l n g₁ : ℕ), l.Prime → 2 * (g₁ : ℤ) - 2 = ((l : ℤ) - 1) * n - 2 * l → ∀ (K : Type) [Field K] (S : Set (ValuationSubring K))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker), GenusFrobeniusHypotheses l 0 S π c →
  ∀ E₁ : Subgroup E, IsOpenSurjectingSubgroup l π c E₁ → ∀ c₁ : Fin n → (π.comp E₁.subtype).ker, (∀ i, ((c₁ i : E₁) : E) = (c i : E) ^ l) →
  ∀ S₁, S ⊆ S₁ → InertiaInnerOutside (π.comp E₁.subtype) S₁ → HyD l g₁ S₁ (π.comp E₁.subtype) c₁
def HypothesisForFilledCurve : Prop :=
  ∀ (l n g₀ : ℕ), l.Prime → 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), HyD l g₀ S π c →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
    (_ : TotallyDisconnectedSpace E') (q : E →* E') (π' : E' →* HE.GK K), Function.Surjective q ∧ π'.comp q = π ∧ CyclicCoverHypotheses l g₀ S π'
def FinHInstC : Prop :=
  ∀ (l n g₁ : ℕ), l.Prime → 2 ≤ g₁ → (l - 1) * (n - 2) = 2 * g₁ → ∀ (K : Type) [Field K] [NumberField K],
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
    (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (S : Set (ValuationSubring K)), S.Finite ∧ Fin0.ContainsPlacesOverPrime l S ∧ CyclicCoverHypotheses l g₁ S π
def LineLayerOrderPrimeMapReduction : Prop := RamifiedLayerGenus → LineLayerHasOrderPrimeMap
def RiemannHurwitzLayerReduction : Prop := LineLayerHasOrderPrimeMap → RiemannHurwitzLayerStatement
def HypothesisForLayerOfLineReduction : Prop := RiemannHurwitzLayerStatement → HypothesisForLayerOfLine
def HypothesisForFilledCurveReduction : Prop := HermiteFrobeniusOpenSubgroup → GenusOneMatchingNumberField → FillingAnyGenus → HypothesisForFilledCurve
def FinHInstCOf : Prop := PuncturedLineHypothesis → KummerRootFixer → HypothesisPassesToLayer → HypothesisForLayerOfLine → HypothesisForFilledCurve → FinHInstC

end PadicSections.G
