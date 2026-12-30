import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingReduction

open B TowerReductionStatements

def GaussRingUniqueExtension₂ : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
  ∃ W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W ∧
    (∀ W' : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W' → W' = W) ∧
    ∃ (L' A' : Type) (_ : Field L') (_ : Field A') (_ : Algebra (HR.kF (K := K) p) L') (_ : Algebra L' A')
      (S' : Fin n → HPlace (HR.kF (K := K) p) L')
      (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
      (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')),
      IsGoodTowerReduction p l g S W S' r be

def FixedSeparatingElement : Prop :=
  ∀ (p n g : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA →
  ∃ t : L, IsSeparatingTranscendental₂ (K := K) t ∧ ∀ g₁, mA g₁ t = t

def ActionReducesModGaussRing : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ (t : L) (u : ValuationSubring (HE.Cl K)) (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S))),
    u ≠ ⊤ → GaussT l _ u t W →
    (∀ W' : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W' → W' = W) →
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HR.kF (K := K) p) L')
    (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')),
    IsGoodTowerReduction p l g S W S' r be →
  ∀ (g₁ : HE.GK K) (σL : L ≃+* L), (∀ c : HE.Cl K, σL (algebraMap _ L c) = algebraMap _ L (g₁ c)) →
    (∀ i, (S i).1.comap σL.symm.toRingHom = (S i).1) → σL t = t → (∀ a : HE.Cl K, g₁ a ∈ u ↔ a ∈ u) →
  ∀ gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S),
    (∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (σL y)) →
  W.comap gh.toRingHom = W ∧
  ∃ phb : twT (HR.kF (K := K) p) L' A' l (Set.range S') ≃+* twT (HR.kF (K := K) p) L' A' l (Set.range S'),
    (∀ (a : W) (h : gh a ∈ W), r ⟨gh a, h⟩ = phb (r a)) ∧ HR.KeepsS l S' phb ∧
    (∀ σ σ' : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S), twIsConj gh σ σ' → twIsConj phb (be σ) (be σ')) ∧
    (∀ d : ℕ, HE.Fr p g₁ u d → (∀ x : L, {y | ∃ m : ℕ, (⇑σL)^[m] x = y}.Finite) → twFrob (p ^ d) phb) ∧
    (HE.InertAt g₁ u → (∀ x : L, algebraMap L _ x ∈ W →
        W.valuation (algebraMap L (twT (HE.Cl K) L A l (Set.range S)) (σL x - x)) < 1) →
      ∀ y : L', phb (algebraMap L' _ y) = algebraMap L' _ y)

def InertiaActsTriviallyModGaussRing : Prop :=
  ∀ (p n g : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA → ∀ t : L, IsSeparatingTranscendental₂ (K := K) t → (∀ g₁, mA g₁ t = t) →
  ∃ S₁ : Set (ValuationSubring K), S₁.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₁ → ∀ g₁ : HE.GK K, HE.InertAt g₁ u →
  ∀ V : ValuationSubring L, GaussL u t V → ∀ x ∈ V, V.valuation (mA g₁ x - x) < 1

end GaussRingReduction
end G
end PadicSections
