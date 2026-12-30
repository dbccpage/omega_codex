import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps

noncomputable section

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

open GenusZeroPrimeToP

variable {K : Type} [Field K]

def IsKummerMapOfFunction (p D : ℕ) (k : HE.GK K → HE.Cl K) (f : K) : Prop :=
  ∃ w : HE.Cl K, w ^ (p ^ D - 1) = algebraMap K (HE.Cl K) f ∧ ∀ g : HE.GK K, k g = g w / w

def SUnitKummerForm (p d0 : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (ka' : Type) [Field ka'] [Algebra ka' K]
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∃ S' : Set (ValuationSubring K), S'.Finite ∧ S ⊆ S' ∧ ∃ (t : ℕ) (h : Fin t → K),
    (∀ i, h i ≠ 0) ∧ (∀ i, ∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S' → v.valuation (h i) = 1) ∧
    ∃ (γ : Fin n × Fin n × Fin n → ℕ → ka') (e : Fin n × Fin n × Fin n → ℕ → Fin t → ℤ),
      ∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D → γ x D ≠ 0 ∧
        IsKummerMapOfFunction p D (ka x D) (algebraMap ka' K (γ x D) * ∏ i, h i ^ e x D i)

def PtsOut (p d0 : ℕ) (S : Set (ValuationSubring K)) {n : ℕ}
    (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∃ a, PointsForRelation p S R a ∧ ∃ be : ℕ → ℕ, (∀ D D', 0 < D → 0 < D' → d0 ∣ D → D ∣ D' → be D' % D = be D % D) ∧
    ∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D → ∃ y w₀ : HE.Cl K, y ≠ 0 ∧ (∀ g, FixesConstantsOfDegree p D g → g y = y) ∧
      w₀ ^ (p ^ D - 1) = xOf a x ^ (p ^ be D) * y ^ (p ^ D - 1) ∧ ∀ g : HE.GK K, ka x D g = g w₀ / w₀

def AuxiliaryStatementTwentyFive : Prop :=
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
    SUnitKummerForm p d0 S ka' ka

def PointsAndLimitExponent : Prop :=
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
    SUnitKummerForm p d0 S ka' ka → PtsOut p d0 S R ka

def AuxiliaryStatementTwentyNine : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] (n d0 : ℕ)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) (a : Fin n → Option (HE.Cl K)) (be : ℕ → ℕ),
    (∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D → ∃ y w₀ : HE.Cl K, y ≠ 0 ∧ (∀ g, FixesConstantsOfDegree p D g → g y = y) ∧
      w₀ ^ (p ^ D - 1) = xOf a x ^ (p ^ be D) * y ^ (p ^ D - 1) ∧ ∀ g : HE.GK K, ka x D g = g w₀ / w₀) →
    ∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D → ∀ g, FixesConstantsOfDegree p D g → ∀ w : HE.Cl K,
      w ^ (p ^ D - 1) = xOf a x → ka x D g = (g w / w) ^ (p ^ be D)

end CrossedMapsToPoints
end G
end PadicSections
