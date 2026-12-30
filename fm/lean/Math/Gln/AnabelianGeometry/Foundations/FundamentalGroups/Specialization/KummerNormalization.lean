import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement02

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def FrobeniusLimitAutomorphism : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (d0 : ℕ) (be : ℕ → ℕ),
    (∀ D D', 0 < D → 0 < D' → d0 ∣ D → D ∣ D' → be D' % D = be D % D) →
    ∃ Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p, ∀ D : ℕ, 0 < D → d0 ∣ D →
      ∀ z : HR.kF (K := K) p, z ^ (p ^ D) = z → Fb z = z ^ (p ^ be D)

def CrossRatiosUnitsOffFinite : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (n : ℕ), 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ a : Fin n → Option (HE.Cl K), HR.PtNorm a → (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) →
  ∃ T : Set (ValuationSubring K), T.Finite ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ →
    HE.below u ∉ T → ∀ x ∈ finiteCuspTriples n, u.valuation (xOf a x) = 1

def FrobeniusElementPowers : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) (d k : ℕ),
    HE.Fr p g u d → 1 ≤ k → HE.Fr p (g ^ k) u (d * k)

def FrobeniusFixesFiniteField : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) (D : ℕ),
    HE.Fr p g u D → FixesConstantsOfDegree p D g

def FrobeniusOnUnitCongruence : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) (D : ℕ),
    HE.Fr p g u D → ∀ w : HE.Cl K, u.valuation (w ^ (p ^ D - 1)) = 1 →
      u.valuation (g w / w - w ^ (p ^ D - 1)) < 1

def ResidueTowerRootsOfUnityConstant : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (n : ℕ) (b : Fin n → Option (HR.kF (K := K) p)) (M : ℕ), 0 < M →
    ∀ y : PrimeToPTowerField p b, y ^ M = 1 → ∃ ζ : HR.kF (K := K) p, y = constInPrimeToPTower p b ζ

def CommonDegreeWithRootsOfUnity : Prop :=
  ∀ (p l d0 d cc : ℕ), p.Prime → l.Prime → l ≠ p → 0 < d0 → 0 < d →
    ∃ D : ℕ, 0 < D ∧ d0 ∣ D ∧ d ∣ D ∧ l ^ cc ∣ p ^ D - 1

def PointReductionOfCrossRatios : Prop :=
  ∀ (p n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] (u : ValuationSubring (HE.Cl K))
    (a : Fin n → Option (HE.Cl K)) (b : Fin n → Option (HR.kF (K := K) p))
    (τ : HR.kF (K := K) p ≃+* HR.kF (K := K) p), HR.PtNorm a → HR.PtNorm b →
    (∀ x ∈ finiteCuspTriples n, u.valuation (xOf a x - ((τ (xOf b x) : HR.kF (K := K) p) : HE.Cl K)) < 1) →
    ∀ i, RedEq p u (a i) ((b i).map τ)

end GenusZeroPrimeToP
end G
end PadicSections
