import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.HyperbolicCurves
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BirationalSections.TripodTowerMaps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.LayerReduction

noncomputable section

namespace PadicSections
namespace G
namespace SecGc

open B HR SecGH

section Words

variable {K : Type} [Field K]

def HasLocalFrobeniusValuation {T : Type} [Field T] (p : ℕ) (io : HE.Cl K →+* T) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g₀ : HE.GK K, HE.Fr p g₀ u d ∧
    ∃ V : ValuationSubring T, V.comap io = u ∧
      (∀ y ∈ V, ∃ c : kF (K := K) p, V.valuation (y - io (c : HE.Cl K)) < 1) ∧
      ∀ y, s g₀ y ∈ V ↔ y ∈ V

def IsLocalFrobeniusValuationFamily {T : Type} [Field T] (p : ℕ) (io : HE.Cl K →+* T) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) (V : ValuationSubring (HE.Cl K) → ValuationSubring T) : Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g₀ : HE.GK K, HE.Fr p g₀ u d ∧
    (V u).comap io = u ∧
      (∀ y ∈ V u, ∃ c : kF (K := K) p, (V u).valuation (y - io (c : HE.Cl K)) < 1) ∧
      ∀ y, s g₀ y ∈ V u ↔ y ∈ V u

end Words

section Sec0

abbrev ioT {K : Type} [Field K] (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (l : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L) : HE.Cl K →+* twT (HE.Cl K) L A l (Set.range S) :=
  (algebraMap L (twT (HE.Cl K) L A l (Set.range S))).comp (algebraMap (HE.Cl K) L)

def CuspFreeSectionUniquePlace : Prop :=
  ∀ (p l g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin 0 → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S → ¬ CurveSolutionUniqueness.HasModel p L S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA →
  ∀ s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
    SecAct l S mA s →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), IsDensePlaceSet p PL → HasLocalFrobeniusValuation p (ioT L A l S) s PL →
  ∃! W : towerPlace (HE.Cl K) L A l (Set.range S), ∀ g₁, FixesTowerPlace (s g₁) W

def CuspFreeSectionUnramified : Prop :=
  ∀ (p l g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin 0 → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA →
  ∀ s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
    SecAct l S mA s →
  ∃ S₁ : Set (ValuationSubring K), S₁.Finite ∧ SecUnr l S S₁ s

def PointConditionOfLocal : Prop :=
  ∀ (p l g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin 0 → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA →
  ∀ s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
    SecAct l S mA s →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), HasLocalFrobeniusValuation p (ioT L A l S) s PL →
  ∃ S₂ : Set (ValuationSubring K), S₂.Finite ∧ FrobeniusPointCondition l S p g {u | u ∈ PL ∧ HE.below u ∉ S₂} s

def DensityOffFiniteSet : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (PL : Set (ValuationSubring (HE.Cl K))) (S : Set (ValuationSubring K)),
    IsDensePlaceSet p PL → S.Finite → IsDensePlaceSet p {u | u ∈ PL ∧ HE.below u ∉ S}

theorem secGc_frobeniusPointCondition_mono {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L]
    [Algebra L A] {l n : ℕ} {S : Fin n → HPlace (HE.Cl K) L} {p g : ℕ}
    {PL PL' : Set (ValuationSubring (HE.Cl K))}
    {s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))}
    (hle : PL' ⊆ PL) (h : FrobeniusPointCondition l S p g PL s) : FrobeniusPointCondition l S p g PL' s :=
  fun u hu => h u (hle hu)

theorem secGc_unr_mono {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L]
    [Algebra L A] {l n : ℕ} {S : Fin n → HPlace (HE.Cl K) L} {S₁ S₀ : Set (ValuationSubring K)}
    {s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))}
    (hle : S₁ ⊆ S₀) (h : SecUnr l S S₁ s) : SecUnr l S S₀ s :=
  fun u hu hb g₁ hg σ x => h u hu (fun h' => hb (hle h')) g₁ hg σ x

theorem noncuspidal_of_cuspFree_closure {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L]
    [Algebra L A] {l : ℕ} (S : Fin 0 → HPlace (HE.Cl K) L) (W : towerPlace (HE.Cl K) L A l (Set.range S)) :
    IsNoncuspidalTowerPlace l S W := by
  rintro ⟨V, ⟨i, -⟩, -⟩
  exact i.elim0

theorem cuspFreeSectionUniquePlace_of_sectionTheorem (hG : NonisotrivialSectionTheorem) (hU : CuspFreeSectionUnramified) (hP : PointConditionOfLocal) (hD : DensityOffFiniteSet) : CuspFreeSectionUniquePlace := by
  intro p l g hp hl hpl ka K _ _ _ _ _ hK L A _ _ _ _ S hC hM mA hA s hs PL hDen hLoc
  obtain ⟨S₁, hS₁, hU₁⟩ := hU p l g hp hl hpl ka K hK L A S hC mA hA s hs
  obtain ⟨S₂, hS₂, hP₂⟩ := hP p l g hp hl hpl ka K hK L A S hC mA hA s hs PL hLoc
  have hW := hG p l 0 g hp hl hpl ka K hK L A S hC hM mA hA s hs (S₁ ∪ S₂) (hS₁.union hS₂)
    (secGc_unr_mono Set.subset_union_left hU₁) {u | u ∈ PL ∧ HE.below u ∉ S₁ ∪ S₂}
    (fun u hu => hu.2) (hD p K PL _ hDen (hS₁.union hS₂))
    (fun u hu => hP₂ u ⟨hu.1, fun h => hu.2 (Or.inr h)⟩)
  obtain ⟨W, hW1, hW2⟩ := hW
  exact ⟨W, hW1.2, fun W' h' => hW2 W' ⟨noncuspidal_of_cuspFree_closure S W', h'⟩⟩

end Sec0

section LocalSectionFamily₂

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]

abbrev ioI (T : IntermediateField L A) : HE.Cl K →+* T :=
  (algebraMap L T).comp (algebraMap (HE.Cl K) L)

abbrev cuspFreeTowerOverLayer (l : ℕ) (L' : IntermediateField L A) : IntermediateField L' A :=
  letI := GenRigAlg (HE.Cl K) L A L'
  twT (HE.Cl K) L' A l (∅ : Set (HPlace (HE.Cl K) L'))

def SecTHyps (p l g : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] {n : ℕ}
    (S : Fin n → HPlace (HE.Cl K) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ B.IsFunField ka K ∧ IsHyperbolicCurveData (HE.Cl K) L A g S ∧ ¬ CurveSolutionUniqueness.HasModel p L S ∧
  IsGalois L T ∧ twT (HE.Cl K) L A l (Set.range S) ≤ T ∧
  (∀ L' : IntermediateField L A, L' ≤ T → FiniteDimensional L L' →
    ∀ y ∈ cuspFreeTowerOverLayer (K := K) l L', (y : A) ∈ T) ∧
  (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) ∧
  (∀ g₁ (x : HE.Cl K), s g₁ (ioI T x) = ioI T (g₁ x)) ∧
  (∀ g₁ (y : L), ∃ y' : L, s g₁ (algebraMap L T y) = algebraMap L T y') ∧
  (∀ x : T, IsOpen {g₁ : HE.GK K | s g₁ x = x}) ∧
  IsDensePlaceSet p PL ∧ HasLocalFrobeniusValuation p (ioI T) s PL

def HasUniqueStableValuationRing (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) : Prop :=
  ∃! W : ValuationSubring T, W ≠ ⊤ ∧ (∀ x : HE.Cl K, ioI T x ∈ W) ∧ ∀ g₁ y, s g₁ y ∈ W ↔ y ∈ W

def TowerSectionUniquePlace : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    SecTHyps p l g ka S T s PL → HasUniqueStableValuationRing T s

def IsStableLayerWithoutModel (p : ℕ) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) (L' : IntermediateField L A) : Prop :=
  L' ≤ T ∧ FiniteDimensional L L' ∧ IsGalois L L' ∧
  (∀ g₁ (x : T), (x : A) ∈ L' → ((s g₁ x : T) : A) ∈ L') ∧
  letI := GenRigAlg (HE.Cl K) L A L'
  (∃ g' : ℕ, 2 ≤ g' ∧ B.IsGenus (HE.Cl K) L' (g' : ℤ)) ∧
  ¬ CurveSolutionUniqueness.HasModel p L' (Fin.elim0 : Fin 0 → HPlace (HE.Cl K) L')

def HasUniqueStablePlaceOnLayer (l : ℕ) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) (L' : IntermediateField L A) :
    Prop :=
  ∃! W' : ValuationSubring (cuspFreeTowerOverLayer (K := K) l L'), W' ≠ ⊤ ∧
    (∀ x : HE.Cl K, (algebraMap L' _ (algebraMap L L' (algebraMap (HE.Cl K) L x))) ∈ W') ∧
    ∀ g₁ (x : T) (y y' : cuspFreeTowerOverLayer (K := K) l L'), (x : A) = (y : A) →
      ((s g₁ x : T) : A) = (y' : A) → (y' ∈ W' ↔ y ∈ W')

def LayerInGoodLayer : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    SecTHyps p l g ka S T s PL →
    ∀ Z : IntermediateField L A, Z ≤ T → FiniteDimensional L Z → ∃ L', Z ≤ L' ∧ IsStableLayerWithoutModel p T s L'

def GoodLayerUniquePlace : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    SecTHyps p l g ka S T s PL → ∀ L', IsStableLayerWithoutModel p T s L' → HasUniqueStablePlaceOnLayer l T s L'

def GoodLayerPlacesGlue : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    SecTHyps p l g ka S T s PL →
    (∀ Z : IntermediateField L A, Z ≤ T → FiniteDimensional L Z → ∃ L', Z ≤ L' ∧ IsStableLayerWithoutModel p T s L') →
    (∀ L', IsStableLayerWithoutModel p T s L' → HasUniqueStablePlaceOnLayer l T s L') → HasUniqueStableValuationRing T s

def CuspFreeTowerMonotone : Prop :=
  ∀ (K : Type) [Field K] (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (l : ℕ)
    (g n : ℕ) (S : Fin n → HPlace (HE.Cl K) L), l.Prime → IsHyperbolicCurveData (HE.Cl K) L A g S →
    ∀ (L' L'' : IntermediateField L A), L' ≤ L'' → FiniteDimensional L L' → FiniteDimensional L L'' →
    ∀ y ∈ cuspFreeTowerOverLayer (K := K) l L', ∃ y' ∈ cuspFreeTowerOverLayer (K := K) l L'', (y : A) = (y' : A)

theorem towerSectionUniquePlace_of_goodLayer (hL : LayerInGoodLayer) (hO : GoodLayerUniquePlace) (hU : GoodLayerPlacesGlue) : TowerSectionUniquePlace := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ n S T s PL hy
  exact hU p l g ka K L A n S T s PL hy (hL p l g ka K L A n S T s PL hy) (hO p l g ka K L A n S T s PL hy)

end LocalSectionFamily₂

section BirU

def BirationalSectionHypotheses (l p : ℕ) {K : Type} [Field K] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (T : Type) [Field T] [Algebra (HE.Cl K) T] (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) (V : ValuationSubring (HE.Cl K) → ValuationSubring T) : Prop :=
  p.Prime ∧ l.Prime ∧ l ≠ p ∧ B.IsFunField ka K ∧ FiniteSupportSections.IsSemilinearGaloisAction T s ∧ (∀ x : T, ∃ y : T, y ^ l = x) ∧
  IsDensePlaceSet p PL ∧ IsLocalFrobeniusValuationFamily p (algebraMap (HE.Cl K) T) s PL V

def IsStablePlaceWithResidueMap {K : Type} [Field K] (T : Type) [Field T] [Algebra (HE.Cl K) T] (s : HE.GK K → (T ≃+* T))
    (W : ValuationSubring T) (hW : ∀ x : HE.Cl K, algebraMap (HE.Cl K) T x ∈ W) (ev : W →+* HE.Cl K) : Prop :=
  (∀ g y, s g y ∈ W ↔ y ∈ W) ∧ (∀ x : HE.Cl K, ev ⟨algebraMap (HE.Cl K) T x, hW x⟩ = x) ∧
    (∀ w : W, ev w = 0 ↔ W.valuation (w : T) < 1)

def BirationalSectionStablePlace : Prop :=
  ∀ (l p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (T : Type) [Field T] [Algebra (HE.Cl K) T] (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) (V : ValuationSubring (HE.Cl K) → ValuationSubring T),
    BirationalSectionHypotheses l p ka T s PL V →
  ∃ (W : ValuationSubring T) (hW : ∀ x : HE.Cl K, algebraMap (HE.Cl K) T x ∈ W) (ev : W →+* HE.Cl K),
    IsStablePlaceWithResidueMap T s W hW ev ∧
    ∀ f : W, ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u ∈ PL, HE.below u ∉ S →
      (V u).valuation ((f : T) - algebraMap (HE.Cl K) T (ev f)) < 1

def StablePlaceResidueMapExists : Prop :=
  ∀ (l p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (T : Type) [Field T] [Algebra (HE.Cl K) T] (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) (V : ValuationSubring (HE.Cl K) → ValuationSubring T),
    BirationalSectionHypotheses l p ka T s PL V →
  ∃ (W : ValuationSubring T) (hW : ∀ x : HE.Cl K, algebraMap (HE.Cl K) T x ∈ W) (ev : W →+* HE.Cl K),
    IsStablePlaceWithResidueMap T s W hW ev

def AutTrivialOnTorsionIsIdentity : Prop :=
  ∀ (l p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (T : Type) [Field T] [Algebra (HE.Cl K) T] (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) (V : ValuationSubring (HE.Cl K) → ValuationSubring T),
    BirationalSectionHypotheses l p ka T s PL V →
  ∀ (W : ValuationSubring T) (hW : ∀ x : HE.Cl K, algebraMap (HE.Cl K) T x ∈ W) (ev : W →+* HE.Cl K),
  ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → (∀ h ∈ H, ∀ y, s h y ∈ W ↔ y ∈ W) →
    (∀ x : HE.Cl K, ev ⟨algebraMap (HE.Cl K) T x, hW x⟩ = x) →
    (∀ w : W, ev w = 0 ↔ W.valuation (w : T) < 1) →
  ∀ (f : W) (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → ev f ∈ u →
  ∀ (d : ℕ) (g₀ : HE.GK K), HE.DegIs p u d → HE.Fr p g₀ u d →
  ∀ V₁ : ValuationSubring T, V₁.comap (algebraMap (HE.Cl K) T) = u →
    (∀ y ∈ V₁, ∃ c : kF (K := K) p, V₁.valuation (y - algebraMap (HE.Cl K) T (c : HE.Cl K)) < 1) →
    (∀ y, s g₀ y ∈ V₁ ↔ y ∈ V₁) →
    V₁.valuation ((f : T) - algebraMap (HE.Cl K) T (ev f)) < 1

def IntegralAtAlmostAllPlaces : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ x : HE.Cl K, ∃ S : Set (ValuationSubring K), S.Finite ∧
    ∀ u : ValuationSubring (HE.Cl K), HE.below u ∉ S → x ∈ u

def TwoValuationRingsFrobenius : Prop :=
  ∀ (l p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → l.Prime → l ≠ p → B.IsFunField ka K →
  ∀ (T : Type) [Field T] (io : kF (K := K) p →+* T), (∀ x : T, ∃ y : T, y ^ l = x) →
  ∀ (d : ℕ) (ph : T ≃+* T), 1 ≤ d → (∀ c, ph (io c) = io (c ^ (p ^ d))) →
    (∀ x : T, {y | ∃ m : ℕ, (⇑ph)^[m] x = y}.Finite) →
  ∀ V₁ V₂ : ValuationSubring T, (∀ c, io c ∈ V₁) → (∀ c, io c ∈ V₂) →
    (∀ y ∈ V₁, ∃ c, V₁.valuation (y - io c) < 1) → (∀ y ∈ V₂, ∃ c, V₂.valuation (y - io c) < 1) →
    (∀ y, ph y ∈ V₁ ↔ y ∈ V₁) → (∀ y, ph y ∈ V₂ ↔ y ∈ V₂) → V₁ = V₂

def UniqueValueAtStableRings : Prop :=
  ∀ (l p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (T : Type) [Field T] [Algebra (HE.Cl K) T] (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) (V : ValuationSubring (HE.Cl K) → ValuationSubring T),
    BirationalSectionHypotheses l p ka T s PL V →
  ∀ f : T, ∃ y : Option (HE.Cl K),
  ∀ (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → ∀ (d : ℕ) (g₀ : HE.GK K), HE.Fr p g₀ u d →
  ∀ V₁ : ValuationSubring T, V₁.comap (algebraMap (HE.Cl K) T) = u →
    (∀ y ∈ V₁, ∃ c : kF (K := K) p, V₁.valuation (y - algebraMap (HE.Cl K) T (c : HE.Cl K)) < 1) →
    (∀ y, s g₀ y ∈ V₁ ↔ y ∈ V₁) →
    (y = none → f ∉ V₁) ∧ ∀ x, y = some x →
      (x ∈ u → V₁.valuation (f - algebraMap (HE.Cl K) T x) < 1) ∧ (x ∉ u → f ∉ V₁)

theorem birationalSectionStablePlace_of_parts (h1 : StablePlaceResidueMapExists) (h2 : AutTrivialOnTorsionIsIdentity) (hA : IntegralAtAlmostAllPlaces) : BirationalSectionStablePlace := by
  intro l p ka K _ _ _ _ _ T _ _ s PL V hy
  obtain ⟨W, hW, ev, hPl⟩ := h1 l p ka K T s PL V hy
  refine ⟨W, hW, ev, hPl, fun f => ?_⟩
  obtain ⟨S, hS, hSu⟩ := hA p ka K hy.2.2.2.1 (ev f)
  refine ⟨S, hS, fun u hu hb => ?_⟩
  obtain ⟨d, hd, g₀, hg₀, hc, hr, hk⟩ := hy.2.2.2.2.2.2.2 u hu
  exact h2 l p ka K T s PL V hy W hW ev ⊤ isOpen_univ (fun h _ y => hPl.1 h y) hPl.2.1 hPl.2.2 f u (fun h => hy.2.2.2.2.2.2.1.1 (h ▸ hu)) (hSu u hb) d g₀ hd hg₀
    (V u) hc hr hk

end BirU

end SecGc
end G
end PadicSections
