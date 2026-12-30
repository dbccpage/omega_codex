import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.HyperbolicCurves

noncomputable section

namespace PadicSections
namespace G
namespace SecGExPt

open B HR SecGH

def PlacesOffSet {K : Type} [Field K] (S₀ : Set (ValuationSubring K)) : Set (ValuationSubring (HE.Cl K)) :=
  {u | u ≠ ⊤ ∧ HE.below u ∉ S₀}

def FixedPointGivesSection : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA →
  ∀ y : HPlace (HE.Cl K) L, y ∉ Set.range S → (∀ g₁, y.1.comap (mA g₁).symm.toRingHom = y.1) →
  ∀ W : towerPlace (HE.Cl K) L A l (Set.range S),
    W.1.comap (algebraMap L (twT (HE.Cl K) L A l (Set.range S))) = y.1 →
  ∃ (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (S₀ : Set (ValuationSubring K)),
    SecAct l S mA s ∧ S₀.Finite ∧ SecUnr l S S₀ s ∧ FrobeniusPointCondition l S p g (PlacesOffSet S₀) s ∧ ∀ g₁, FixesTowerPlace (s g₁) W

def FixedPointGivesSectionDense : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA →
  ∀ y : HPlace (HE.Cl K) L, y ∉ Set.range S → (∀ g₁, y.1.comap (mA g₁).symm.toRingHom = y.1) →
  ∀ W : towerPlace (HE.Cl K) L A l (Set.range S),
    W.1.comap (algebraMap L (twT (HE.Cl K) L A l (Set.range S))) = y.1 →
  ∃ (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (S₀ : Set (ValuationSubring K)),
    SecAct l S mA s ∧ S₀.Finite ∧ SecUnr l S S₀ s ∧ IsDensePlaceSet p (PlacesOffSet S₀) ∧ FrobeniusPointCondition l S p g (PlacesOffSet S₀) s ∧
      ∀ g₁, FixesTowerPlace (s g₁) W

end SecGExPt
end G
end PadicSections
