import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction

noncomputable section

namespace PadicSections
namespace G
namespace TowerReductionStatements

open B

section Defs

variable {K L : Type} [Field K] [Field L] [Algebra (HE.Cl K) L]

def IsSeparatingTranscendental₂ (t : L) : Prop :=
  Transcendental (HE.Cl K) t ∧ Algebra.IsSeparable (IntermediateField.adjoin (HE.Cl K) {t}) L

def GaussL (u : ValuationSubring (HE.Cl K)) (t : L) (V : ValuationSubring L) : Prop :=
  (∀ c : HE.Cl K, algebraMap (HE.Cl K) L c ∈ V ↔ c ∈ u) ∧
  ∀ f : Polynomial (HE.Cl K), (∀ i, f.coeff i ∈ u) → (∃ i, u.valuation (f.coeff i) = 1) →
    V.valuation (f.eval₂ (algebraMap (HE.Cl K) L) t) = 1

variable {A : Type} [Field A] [Algebra L A]

def GaussT (l : ℕ) (S : Set (HPlace (HE.Cl K) L)) (u : ValuationSubring (HE.Cl K)) (t : L)
    (W : ValuationSubring (twT (HE.Cl K) L A l S)) : Prop :=
  GaussL u t (W.comap (algebraMap L (twT (HE.Cl K) L A l S)))

def IsGoodTowerReduction (p l g : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L)
    (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)))
    {L' A' : Type} [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HR.kF (K := K) p) L')
    (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')) : Prop :=
  HR.IsHyperbolicCurveData (HR.kF (K := K) p) L' A' g S' ∧
  Function.Surjective r ∧ (∀ a : W, r a = 0 ↔ W.valuation (a : twT (HE.Cl K) L A l (Set.range S)) < 1) ∧
  (∀ (c : HR.kF (K := K) p) (h : algebraMap L _ (algebraMap (HE.Cl K) L c) ∈ W),
    r ⟨_, h⟩ = algebraMap L' _ (algebraMap _ L' c)) ∧
  (∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : L', r ⟨_, h⟩ = algebraMap L' _ y) ∧
  (∀ y : L', ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap L' _ y) ∧
  (∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (a : twT (HE.Cl K) L A l (Set.range S)),
    σ a ∈ W ↔ a ∈ W) ∧
  (∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a)) ∧
  ∀ (i : Fin n) (Wp : towerPlace (HE.Cl K) L A l (Set.range S)), twOverSet (HE.Cl K) L {S i} _ Wp.1 →
    ∃ Wq : towerPlace (HR.kF (K := K) p) L' A' l (Set.range S'),
      twOverSet (HR.kF (K := K) p) L' {S' i} _ Wq.1 ∧
      (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

end Defs

def GaussRingUniqueExtension₂ : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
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
  ∀ (p n g : ℕ), p.Prime → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA →
  ∃ t : L, IsSeparatingTranscendental₂ (K := K) t ∧ ∀ g₁, mA g₁ t = t

def ActionReducesModGaussRing : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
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
  ∀ (p n g : ℕ), p.Prime → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA → ∀ t : L, IsSeparatingTranscendental₂ (K := K) t → (∀ g₁, mA g₁ t = t) →
  ∃ S₁ : Set (ValuationSubring K), S₁.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₁ → ∀ g₁ : HE.GK K, HE.InertAt g₁ u →
  ∀ V : ValuationSubring L, GaussL u t V → ∀ x ∈ V, V.valuation (mA g₁ x - x) < 1

end TowerReductionStatements
end G
end PadicSections
