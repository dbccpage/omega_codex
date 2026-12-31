import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.ConstantCurves
import Gln.AnabelianGeometry.Foundations.Statements.Sections.BaseChangeOfMarkedCurve

noncomputable section

namespace PadicSections
namespace G
namespace SecAll

open B HR SecGH SecGc ConstantCurveSections ProSigmaTower ProSigmaTower.CurveModelDescent ModelTowerLift

variable {K : Type} [Field K]

def AllHyps (p l g : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] {n : ℕ}
    (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ B.IsFunField ka K ∧ IsHyperbolicCurveData (HE.Cl K) L A g S ∧ CurveWithGaloisAction.IsCompatibleGaloisAction S mA ∧
  SecAct l S mA s ∧ IsDensePlaceSet p PL ∧ HasLocalFrobeniusValuation p (ioT L A l S) s PL

def ModOut (p l g : ℕ) {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] {n : ℕ}
    (S : Fin n → HPlace (HE.Cl K) L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    {L₁ A₁ : Type} [Field L₁] [Field A₁] [Algebra (kF (K := K) p) L₁] [Algebra L₁ A₁] (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (kF (K := K) p) L₁)
    (io : twT (kF (K := K) p) L₁ A₁ l (Set.range S₁) →+* twT (HE.Cl K) L A l (Set.range S))
    (s₁ : HE.GK K → (twT (kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃+* twT (kF (K := K) p) L₁ A₁ l (Set.range S₁))) :
    Prop :=
  IsHyperbolicCurveData (kF (K := K) p) L₁ A₁ g S₁ ∧
  (∀ x : L₁, io (algebraMap L₁ _ x) = algebraMap L _ (jL x)) ∧
  (∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ ∃ y₁, io y₁ = y) ∧
  (∀ g₁ y₁, io (s₁ g₁ y₁) = s g₁ (io y₁)) ∧
  (∀ g₁ g₂ x, s₁ (g₁ * g₂) x = s₁ g₁ (s₁ g₂ x)) ∧
  (∀ g₁ (x y : kF (K := K) p), (y : HE.Cl K) = g₁ (x : HE.Cl K) →
    s₁ g₁ (constantsToIntermediateField (K := K) (p := p) _ x) = constantsToIntermediateField (K := K) (p := p) _ y) ∧
  (∀ g₁ (y : L₁), ∃ y' : L₁, s₁ g₁ (algebraMap L₁ _ y) = algebraMap L₁ _ y') ∧
  (∀ x, IsOpen {g₁ : HE.GK K | s₁ g₁ x = x})

def HyperbolicSectionsDichotomy : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (PL : Set (ValuationSubring (HE.Cl K))),
    AllHyps p l g ka S mA s PL →
    (¬ CurveSolutionUniqueness.HasModel p L S → HasUniqueStableValuationRing (twT (HE.Cl K) L A l (Set.range S)) s) ∧
    ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (kF (K := K) p) L₁) (jL : L₁ →+* L)
      (S₁ : Fin n → HPlace (kF (K := K) p) L₁),
      MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (kF (K := K) p) (kF (K := K) p).subtype L₁ jL S₁ →
      ∃ (A₁ : Type) (_ : Field A₁) (_ : Algebra L₁ A₁)
        (io : twT (kF (K := K) p) L₁ A₁ l (Set.range S₁) →+* twT (HE.Cl K) L A l (Set.range S))
        (s₁ : HE.GK K →
          (twT (kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃+* twT (kF (K := K) p) L₁ A₁ l (Set.range S₁))),
        ModOut p l g S s jL S₁ io s₁ ∧
        KeptPlaceResidueMap (K := K) (p := p) (twT (kF (K := K) p) L₁ A₁ l (Set.range S₁)) s₁

def AuxiliaryStatementTwentySix : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (PL : Set (ValuationSubring (HE.Cl K))),
    AllHyps p l g ka S mA s PL → ¬ CurveSolutionUniqueness.HasModel p L S →
      SecTHyps p l g ka S (twT (HE.Cl K) L A l (Set.range S)) s PL

def HyperbolicSectionFirstStatement : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (PL : Set (ValuationSubring (HE.Cl K))),
    AllHyps p l g ka S mA s PL →
    ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (kF (K := K) p) L₁) (jL : L₁ →+* L)
      (S₁ : Fin n → HPlace (kF (K := K) p) L₁),
      MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (kF (K := K) p) (kF (K := K) p).subtype L₁ jL S₁ →
      ∃ (A₁ : Type) (_ : Field A₁) (_ : Algebra L₁ A₁)
        (io : twT (kF (K := K) p) L₁ A₁ l (Set.range S₁) →+* twT (HE.Cl K) L A l (Set.range S))
        (s₁ : HE.GK K →
          (twT (kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃+* twT (kF (K := K) p) L₁ A₁ l (Set.range S₁))),
        ModOut p l g S s jL S₁ io s₁

def ConstantCurveTowerGalois : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L₁ A₁ : Type) [Field L₁] [Field A₁] [Algebra (kF (K := K) p) L₁]
    [Algebra L₁ A₁] (n : ℕ) (S₁ : Fin n → HPlace (kF (K := K) p) L₁), p.Prime → l.Prime → p ≠ l →
    B.IsFunField ka K → IsHyperbolicCurveData (kF (K := K) p) L₁ A₁ g S₁ →
    IsGalois L₁ (twT (kF (K := K) p) L₁ A₁ l (Set.range S₁)) ∧
    IsClosedUnderCuspFreeTowers (K := K) (p := p) l (twT (kF (K := K) p) L₁ A₁ l (Set.range S₁))

def HyperbolicSectionThirdStatement : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (PL : Set (ValuationSubring (HE.Cl K))),
    AllHyps p l g ka S mA s PL →
    ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (kF (K := K) p) L₁) (jL : L₁ →+* L)
      (S₁ : Fin n → HPlace (kF (K := K) p) L₁),
      MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (kF (K := K) p) (kF (K := K) p).subtype L₁ jL S₁ →
    ∀ (A₁ : Type) (_ : Field A₁) (_ : Algebra L₁ A₁)
      (io : twT (kF (K := K) p) L₁ A₁ l (Set.range S₁) →+* twT (HE.Cl K) L A l (Set.range S))
      (s₁ : HE.GK K →
        (twT (kF (K := K) p) L₁ A₁ l (Set.range S₁) ≃+* twT (kF (K := K) p) L₁ A₁ l (Set.range S₁))),
      ModOut p l g S s jL S₁ io s₁ → HasLocalFrobeniusProperValuation (K := K) (p := p) _ s₁ PL

theorem secAll_of (hT : TowerSectionUniquePlace) (hH : TowerSectionKeptPlace) (ha : AuxiliaryStatementTwentySix) (h1 : HyperbolicSectionFirstStatement) (h2 : ConstantCurveTowerGalois) (h3 : HyperbolicSectionThirdStatement) :
    HyperbolicSectionsDichotomy := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ n S mA s PL hy
  refine ⟨fun hM => hT p l g ka K L A n S _ s PL (ha p l g ka K L A n S mA s PL hy hM), ?_⟩
  intro L₁ _ _ jL S₁ hLkg
  obtain ⟨A₁, _, _, io, s₁, hO⟩ := h1 p l g ka K L A n S mA s PL hy L₁ _ _ jL S₁ hLkg
  refine ⟨A₁, _, _, io, s₁, hO, ?_⟩
  obtain ⟨hp, hl, hpl, hK, -, -, -, hD, -⟩ := id hy
  obtain ⟨hC₁, -, -, -, hmul, hk, hkeep, hopen⟩ := id hO
  obtain ⟨hG, hCl⟩ := h2 p l g ka K L₁ A₁ n S₁ hp hl hpl hK hC₁
  exact hH p l g ka K L₁ A₁ n S₁ _ s₁ PL
    ⟨hp, hl, hpl, hK, hC₁, hG, le_rfl, hCl, hmul, hk, hkeep, hopen, hD,
      h3 p l g ka K L A n S mA s PL hy L₁ _ _ jL S₁ hLkg A₁ _ _ io s₁ hO⟩

end SecAll
end G
end PadicSections
