import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.IsomorphicReductions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.SingleWeightLattice
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredModuleCocycle.StepStatements
noncomputable section
open Classical
namespace PadicSections.G.MaximalUnramifiedExtension
open PadicSections.B PadicSections.V
def Mx (Ω L A : Type) [Field Ω] [Field L] [Field A] [Algebra Ω L] [Algebra L A] : IntermediateField L A :=
  ⨆ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧ ShafarevichCurves.ActsFreelyOnPlaces Ω L E}, E.1
section
variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra (HE.Cl K) L] [Algebra L M]
def ct (L M : Type) [Field L] [Field M] [Algebra (HE.Cl K) L] [Algebra L M] : HE.Cl K →+* M := (algebraMap L M).comp (algebraMap _ L)
def IsFiniteGaloisLayer (Z : IntermediateField L M) : Prop := FiniteDimensional L Z ∧ IsGalois L Z
def PrimePowerTowerOver (l : ℕ) (Z : IntermediateField L M) : IntermediateField L M :=
  ⨆ E : {E : IntermediateField L M // IsFiniteGaloisLayer E ∧ Z ≤ E ∧ ∃ a : ℕ, Module.finrank L E = Module.finrank L Z * l ^ a}, E.1
def StabilisesValuationOnSubfield (B : IntermediateField L M) (θ : RingAut M) (V : ValuationSubring M) : Prop := ∀ y ∈ B, θ y ∈ V ↔ y ∈ V
def AgreeOnIntermediateField (B : IntermediateField L M) (V V' : ValuationSubring M) : Prop := ∀ y ∈ B, y ∈ V ↔ y ∈ V'
def IsStrictlyInsideGaussProlongation (x : L) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring M) : Prop := ∃ w : ValuationSubring M, V < w ∧
  (∀ c, ct L M c ∈ w ↔ c ∈ u) ∧ ∀ c ∈ u, w.valuation (algebraMap L M x - ct L M c) = 1
def IsSmoothActionFixing (F₀ : Set L) (H : Subgroup (HE.GK K)) (t : H →* RingAut M) : Prop := (∀ y, IsOpen {g | t g y = y}) ∧
  (∀ (g : H) c, t g (ct L M c) = ct L M (g.1 c)) ∧ ∀ g, ∀ a ∈ F₀, t g (algebraMap L M a) = algebraMap L M a
abbrev GaloisActionOnField (K M : Type) [Field K] [Field M] := (⊤ : Subgroup (HE.GK K)) →* RingAut M
def PlacewiseActionCondition (l : ℕ) (x : L) (Z : IntermediateField L M) (S : Set (ValuationSubring K)) (s : GaloisActionOnField K M) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∃ V, IsStrictlyInsideGaussProlongation x u V ∧ ∀ g, (∀ c, g.1 c ∈ u ↔ c ∈ u) → StabilisesValuationOnSubfield (PrimePowerTowerOver l Z) (s g) V
def FinitePlaceSetOnStableLevels (l : ℕ) (x : L) (s : GaloisActionOnField K M) : Prop := ∀ Z : IntermediateField L M, IsFiniteGaloisLayer Z → (∀ g, ∀ y ∈ Z, s g y ∈ Z) →
  ∃ S : Set (ValuationSubring K), S.Finite ∧ PlacewiseActionCondition l x Z S s
def HasConstantValueOffS (x : L) (S : Set (ValuationSubring K)) (s : GaloisActionOnField K M) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∃ V : ValuationSubring M, (∀ c, ct L M c ∈ V ↔ c ∈ u) ∧
    (algebraMap L M x ∈ V → ∃ c : HE.Cl K, V.valuation (algebraMap L M x - ct L M c) < 1) ∧ ∀ g, (∀ c, g.1 c ∈ u ↔ c ∈ u) → ∀ y, s g y ∈ V ↔ y ∈ V
def IntertwinesActionsOnSubset (B : Set M) {H : Type} (t t' : H → RingAut M) (f : M ≃ₐ[L] M) : Prop := ∀ g, ∀ y ∈ B, t' g (f y) = f (t g y)
end
def ForallFunctionFieldTowers (P : ∀ (K L M : Type) [Field K] [Field L] [Field M] [Algebra (HE.Cl K) L] [Algebra L M], ℕ → Set L → L → Prop) : Prop :=
  ∀ (l g : ℕ) (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (HE.Cl K) L]
    [Algebra F L] [Algebra L A] (x : F), l.Prime → TowHyp K F L A → 2 ≤ g → IsGenus (HE.Cl K) L (g : ℤ) → Transcendental K x →
    P K L (Mx (HE.Cl K) L A) l (Set.range (algebraMap F L)) (algebraMap F L x)
def ConjugateOfEqualOnTower : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ l F₀ x => ∀ s s' : GaloisActionOnField K M, IsSmoothActionFixing F₀ ⊤ s → IsSmoothActionFixing F₀ ⊤ s' → FinitePlaceSetOnStableLevels l x s → FinitePlaceSetOnStableLevels l x s' →
  IntertwinesActionsOnSubset (PrimePowerTowerOver l (⊥ : IntermediateField L M) : Set M) s s' (1 : M ≃ₐ[L] M) → ∃ f : M ≃ₐ[L] M, IntertwinesActionsOnSubset Set.univ s s' f
def F0 : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ l F₀ x => ∀ S : Set (ValuationSubring K), S.Finite → ∀ s : ℕ → GaloisActionOnField K M,
  (∀ i, IsSmoothActionFixing F₀ ⊤ (s i) ∧ PlacewiseActionCondition l x (⊥ : IntermediateField L M) S (s i) ∧ FinitePlaceSetOnStableLevels l x (s i)) → ∃ i j, i ≠ j ∧ ∃ f : M ≃ₐ[L] M, IntertwinesActionsOnSubset Set.univ (s i) (s j) f
def FiniteActionClasses : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ _ F₀ x => ∀ S : Set (ValuationSubring K), S.Finite → ∀ s : ℕ → GaloisActionOnField K M,
  (∀ i, IsSmoothActionFixing F₀ ⊤ (s i) ∧ HasConstantValueOffS x S (s i)) → ∃ i j, i ≠ j ∧ ∃ f : M ≃ₐ[L] M, IntertwinesActionsOnSubset Set.univ (s i) (s j) f
def RationalPlaceStatement : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ _ F₀ x => ∀ W : ValuationSubring L, W ≠ ⊤ → (∀ c : HE.Cl K, algebraMap _ L c ∈ W) →
  (∀ a ∈ F₀, a ∈ W → ∃ c : K, W.valuation (a - algebraMap (HE.Cl K) L (algebraMap K _ c)) < 1) → ∃ s : GaloisActionOnField K M, IsSmoothActionFixing F₀ ⊤ s ∧ HasConstantValueOffS x ∅ s
def FiniteActionClassesOnLevel : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ l F₀ x => ∀ S : Set (ValuationSubring K), S.Finite → ∀ s : ℕ → GaloisActionOnField K M,
  (∀ i, IsSmoothActionFixing F₀ ⊤ (s i) ∧ PlacewiseActionCondition l x (⊥ : IntermediateField L M) S (s i)) →
  ∃ i j, i ≠ j ∧ ∃ f : M ≃ₐ[L] M, IntertwinesActionsOnSubset (PrimePowerTowerOver l (⊥ : IntermediateField L M) : Set M) (s i) (s j) f
def FinitePlaceSetForLevel : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ _ _ x => ∀ Z : IntermediateField L M, IsFiniteGaloisLayer Z → ∃ S : Set (ValuationSubring K), S.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ (V : ValuationSubring M) (a : M ≃ₐ[L] M), IsStrictlyInsideGaussProlongation x u V →
    StabilisesValuationOnSubfield Z a.toRingEquiv V → ∀ y ∈ Z, a y = y
def OpenSubgroupActionOnLevel : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ l F₀ x => ∀ (Z : IntermediateField L M) (H : Subgroup (HE.GK K)) (t : H →* RingAut M), IsFiniteGaloisLayer Z →
  IsOpen (H : Set (HE.GK K)) → IsSmoothActionFixing F₀ H t → (∀ g, ∀ y ∈ Z, t g y ∈ Z) → ∃ (H₁ : Subgroup (HE.GK K)) (S : Set (ValuationSubring K)),
    IsOpen (H₁ : Set (HE.GK K)) ∧ S.Finite ∧ ∀ (g : H) (p : ℕ) u, g.1 ∈ H₁ → p.Prime → u ≠ ⊤ → HE.below u ∉ S → HE.Fr p g.1 u 1 →
      ∀ V V', IsStrictlyInsideGaussProlongation x u V → IsStrictlyInsideGaussProlongation x u V' → StabilisesValuationOnSubfield (PrimePowerTowerOver l Z) (t g) V → StabilisesValuationOnSubfield (PrimePowerTowerOver l Z) (t g) V' → AgreeOnIntermediateField Z V V'
def SubgroupActionOnLayerStatement : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ l F₀ x => ∀ (Z : IntermediateField L M) (H : Subgroup (HE.GK K)) (r : ℕ) (t' : H →* RingAut M)
  (t : Fin r → H →* RingAut M) (S : Set (ValuationSubring K)), IsFiniteGaloisLayer Z → IsOpen (H : Set (HE.GK K)) → S.Finite → IsSmoothActionFixing F₀ H t' →
  (∀ i, IsSmoothActionFixing F₀ H (t i)) → (∀ g, ∀ y ∈ Z, t' g y ∈ Z ∧ ∀ i, t i g y = t' g y) →
  (∀ (g : H) (p : ℕ) u, p.Prime → u ≠ ⊤ → HE.below u ∉ S → HE.Fr p g.1 u 1 → ∃ i V V', IsStrictlyInsideGaussProlongation x u V ∧ IsStrictlyInsideGaussProlongation x u V' ∧
    StabilisesValuationOnSubfield (PrimePowerTowerOver l Z) (t i g) V ∧ StabilisesValuationOnSubfield (PrimePowerTowerOver l Z) (t' g) V' ∧ AgreeOnIntermediateField Z V V') →
  ∃ (i : Fin r) (f : M ≃ₐ[L] M), (∀ y ∈ Z, f y = y) ∧ IntertwinesActionsOnSubset (PrimePowerTowerOver l Z : Set M) (t i) t' f
def GaloisLayerFiniteExceptionalSet : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ l F₀ x => ∀ Z : IntermediateField L M, IsFiniteGaloisLayer Z → ∃ S₁ : Set (ValuationSubring K), S₁.Finite ∧
  ∀ (S : Set (ValuationSubring K)) (s : GaloisActionOnField K M), IsSmoothActionFixing F₀ ⊤ s → (∀ g, ∀ y ∈ Z, s g y ∈ Z) → HasConstantValueOffS x S s → PlacewiseActionCondition l x Z (S ∪ S₁) s
def LevelFinitenessOfShafarevich : Prop := Kal.FilteredGaloisIsomorphism → ShafarevichCurves.ShafarevichPrimeLevelStatement → ShafarevichCurves.GoodPlaceDecompositionLift → FiniteActionClassesOnLevel
def FrobeniusStablePlacesImplication : Prop := Kal.FrobeniusStablePlacesOverOnePoint → ShafarevichCurves.ShafarevichPrimeLevelStatement → ShafarevichCurves.GoodPlaceDecompositionLift → OpenSubgroupActionOnLevel
def FrattiniTermImplication : Prop := DegreeOnePlacesDensity → Kal.FrattiniTermTwoPureSteps → ShafarevichCurves.ShafarevichPrimeLevelStatement → ShafarevichCurves.GoodPlaceDecompositionLift → SubgroupActionOnLayerStatement
def HermiteFrobeniusImplication : Prop := HermiteFrobeniusOpenSubgroup → FinitePlaceSetForLevel → OpenSubgroupActionOnLevel → SubgroupActionOnLayerStatement → ConjugateOfEqualOnTower
def TowerFinitenessImplication : Prop := FiniteActionClassesOnLevel → ConjugateOfEqualOnTower → F0
def MaximalUnramifiedFinalImplication : Prop := GaloisLayerFiniteExceptionalSet → F0 → FiniteActionClasses
end PadicSections.G.MaximalUnramifiedExtension

