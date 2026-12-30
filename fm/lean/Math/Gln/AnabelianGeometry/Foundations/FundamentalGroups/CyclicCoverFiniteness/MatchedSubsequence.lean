import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.AutomorphismPrimaryPart
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.GroupStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement

namespace PadicSections.G
open B HR MultiplicityOne₂ Fin1 FinH FrattiniFrame

def CyclicCoverMatchedSubsequence₂ : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S₀ : Set (ValuationSubring K)) (E : Type) [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker), InertiaInnerOutside π S₀ →
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → ∀ (C : Cv l) S lab al ph e, HE.FrobAt (π e) u →
    FrobeniusMarkingWitness π c C S lab (GenusZeroNumberField.nrm u) al ph e → ∀ (p D : ℕ) (e' : E), p.Prime → 1 ≤ D → HE.Fr p (π e') u D →
    IsAlgClosureOfPrimeField p C.k ∧ ∃ ph', FrobeniusMarkingWitness π c C S lab (p ^ D) al ph' e'
def FrobeniusNotInnerModFrattini : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) Q (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), twHypS S → twFrob Q ph →
    ∃ j, ∀ d : towerGaloisGroup₂ C.k C.L C.A l S, ∃ s s', twIsConj ph s s' ∧ (d * s * d⁻¹)⁻¹ * s' ∉ frattiniSeries₂ _ l j
def LabelledCurveTowerStatement : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (C : Cv l) (lab : Fin n → HPlace C.k C.L), Function.Injective lab → twHypS (Set.range lab) → ∀ Q (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)), twFrob Q ph → ∀ et : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* towerGaloisGroup₂ C.k C.L C.A l (Set.range lab),
    (∀ i W, CurveTraceFormula.lies W (lab i) → ∃ W', CurveTraceFormula.lies W' (lab i) ∧ (twStab W).map et.toMulEquiv.toMonoidHom = twStab W') →
    (∃ d, ∀ s s', twIsConj ph s s' → twIsConj ph (et s) (d * et s' * d⁻¹)) →
    ∃ Th, LiesOverAutomorphismsKeepingLabels C (Set.range lab) lab Th ∧ ∀ s, twIsConj Th s (et s)
def FrobeniusDenseOpenSubgroup : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → ∀ H : Subgroup (HE.GK K),
    IsOpen (H : Set (HE.GK K)) → Dense {g : H | ∃ (u : ValuationSubring (HE.Cl K)) (p D : ℕ), u ≠ ⊤ ∧ HE.below u ∉ S ∧
      p.Prime ∧ 1 ≤ D ∧ HE.Fr p (g : HE.GK K) u D}
def LevelBasicProperties : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π₀ : E₀ →* HE.GK K) W (π : E →* HE.GK K) (c : Fin n → π.ker) nu, IsOpenWithInertiaOffS S W → PuncturedAtFixedPointsOver l g₀ S π₀ W π c nu →
    GenusZeroNumberField.Keeps π c ∧ (∀ z : π.ker, (∀ y, z * y = y * z) → z = 1) ∧ IsTopologicallyFG₃ π.ker ∧ (∀ m, IsOpen (frattiniSeries₂ π.ker l m : Set π.ker)) ∧
    (⨅ m, frattiniSeries₂ π.ker l m) = ⊥ ∧ ∃ W₃ : Subgroup (HE.GK K), (∀ g, g ∈ W₃ ↔ ActsInnerModFrattini l 3 π g) ∧ IsOpenWithInertiaOffS S W₃ ∧ W₃ ≤ W ∧
      W₃.relIndex W ≤ (frattiniSeries₂ π.ker l 3).index.factorial
def CurveMapIsMatch : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* G) (c : Fin n → π.ker) (C : Cv l) lab Q al ph e, IsGenus C.k C.L (g₀ : ℤ) →
    FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e → ActsInnerModFrattini l 3 π (π e) → (∃ io, IsCyclicCoverOfGenusZero C lab io) → ∃ be, PreservesCuspGroups π π c c be ∧ MatchesOuterAction π π be (π e) ∧ InnerPowerNormVanishes l c be
def MatchIsCurveMap : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* G) (c : Fin n → π.ker) (C : Cv l) lab Q al ph e, IsGenus C.k C.L (g₀ : ℤ) →
    FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e → ActsInnerModFrattini l 3 π (π e) → ∀ ga, PreservesCuspGroups π π c c ga → MatchesOuterAction π π ga (π e) → InnerPowerNormVanishes l c ga →
    ∃ io jt, IsCyclicCoverOfGenusZero C lab io ∧ TowerMapLiesOver C io jt ∧ ∀ s s', twIsConj jt s s' → al s' = ga (al s)
def FinHDnOf : Prop := HermiteFrobeniusOpenSubgroup → FrobeniusDenseOpenSubgroup
def LevelBasicPropertiesOf : Prop := RestrictToClosedSubgroup → FrobeniusDenseOpenSubgroup → LevelBasicProperties
def CurveMapIsMatchOf : Prop := (∀ n, ConclusionAt₂ n) → GenusZeroQuotientCharacters → CurveMapFixedPlaces → RationalQuotientBranchNumber → CurveMapIsMatch
def MatchIsCurveMapOf : Prop := TorsionClassFromCurve → GenusZeroQuotientCharacters → MatchIsCurveMap
def CyclicCoverFirstStepOfMatching : Prop := (∀ n, M1LimAt n) → RestrictToClosedSubgroup → FrobeniusDenseOpenSubgroup → LevelBasicProperties → CurveMapIsMatch → AutomorphismPrimaryPartStatement → MatchIsCurveMap →
  CyclicCoverFirstStep
def LevelPullbackOf : Prop := RestrictToClosedSubgroup → FrobeniusDenseOpenSubgroup → LevelBasicProperties → LevelModKernelCentraliser → PullbackFromClosedSubgroup → LevelPullback

def LevelsUniformIndexBound : Prop :=
  ∀ (l g₀ r : ℕ) [Fact l.Prime], 2 ≤ g₀ → (l - 1) * (r - 2) = 2 * g₀ → ∀ n, n ≤ r → ∃ B : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [CompactSpace E₀] [T2Space E₀] [TotallyDisconnectedSpace E₀]
    (π₀ : E₀ →* HE.GK K), CyclicCoverHypotheses l g₀ S π₀ →
  ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
    (_ : TotallyDisconnectedSpace E) (W W₃ : Subgroup (HE.GK K)) (π : E →* HE.GK K) (c : Fin n → π.ker) (nu : _),
    IsOpenWithInertiaOffS S W ∧ PuncturedAtFixedPointsOver l g₀ S π₀ W π c nu ∧ (∀ g, g ∈ W₃ ↔ ActsInnerModFrattini l 3 π g) ∧ W₃.index ≤ B
def FiniteOpenSubgroupsOfIndex : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F], IsTopologicallyFG₃ F → ∀ B : ℕ, B ≠ 0 →
    {H : Subgroup F | IsOpen (H : Set F) ∧ H.index = B}.Finite
def CyclicCoverMatchedSubsequence : Prop :=
  ∀ (l g₀ : ℕ), l.Prime → 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)] [∀ i, CompactSpace (E i)]
    [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)] (π : ∀ i, E i →* HE.GK K), (∀ i, CyclicCoverHypotheses l g₀ S (π i)) →
  ∃ (H : Subgroup (HE.GK K)) (φ : ℕ → ℕ), IsOpen (H : Set (HE.GK K)) ∧ StrictMono φ ∧
    ∀ i, ∃ ga, ∀ g ∈ H, MatchesOuterAction (π (φ 0)) (π (φ i)) ga g
def FinHTwOf : Prop := (∀ n, LevelStepAt n) → CyclicCoverFinitenessBase → LevelBasicProperties → CyclicCoverFirstStep → CyclicCoverSecondStep → LevelPullback → UniformIndexBound → LevelsUniformIndexBound
def CyclicCoverMatchedSubsequenceOf : Prop := LevelsUniformIndexBound → RationalQuotientBranchNumber → LevelBasicProperties → CyclicCoverFirstStep → CyclicCoverThirdStep → FiniteOpenSubgroupsOfIndex → CyclicCoverPairDescent →
  CyclicCoverFinitenessDescent → HermiteOpenSubgroupForIndexBound → GenusZeroFiniteOpenSubgroup → CyclicCoverMatchedSubsequence
def FinHUp0Of : Prop := CurveSolutionUniqueness.InnerFormTowerIsomorphism → HermiteFrobeniusOpenSubgroup → FrattiniRigidityAnyCusps → GenusOneMatchingNumberField → Fin1UpAt 0
def FinCOf2 : Prop := CyclicCoverMatchedSubsequence → Fin1UpAt 0 → CyclicCoverFiniteness

end PadicSections.G
