import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.Statement

noncomputable section

namespace PadicSections
namespace G
namespace SUnitKummerRepresentation

open GenusZeroPrimeToP CrossedMapsToPoints

def OrdDvd {K : Type} [Field K] (v : ValuationSubring K) (M : ℕ) (f : K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ v.valuation f = v.valuation c ^ M

def HilbertNinetyRootsOfUnity : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
  B.IsFunField ka' K → ∀ M : ℕ, 0 < M → ¬ p ∣ M →
  ∀ k : HE.GK K → HE.Cl K, (∀ g, k g ^ M = 1) →
    (∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ g, ∀ h ∈ N, k (g * h) = k g) →
    (∀ g h, k (g * h) = k g * g (k h)) →
    ∃ f : K, f ≠ 0 ∧ ∃ w : HE.Cl K, w ^ M = algebraMap K (HE.Cl K) f ∧ ∀ g : HE.GK K, k g = g w / w

def KummerRadicandOrderDivisible : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
  B.IsFunField ka' K → ∀ M : ℕ, 0 < M → ¬ p ∣ M →
  ∀ f : K, f ≠ 0 → ∀ w : HE.Cl K, w ^ M = algebraMap K (HE.Cl K) f →
  ∀ v : ValuationSubring K, v ≠ ⊤ →
    (∀ W : ValuationSubring (HE.Cl K), HE.below W = v → ∀ g : HE.GK K, HE.InertAt g W → g w = w) →
    OrdDvd v M f

def ClassStatement₂ : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
  B.IsFunField ka' K → ∀ S : Set (ValuationSubring K), S.Finite →
  ∃ S' : Set (ValuationSubring K), S'.Finite ∧ S ⊆ S' ∧
    ∀ M : ℕ, 0 < M → ∀ f : K, f ≠ 0 → (∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S → OrdDvd v M f) →
      ∃ g0 : K, g0 ≠ 0 ∧ ∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S' → v.valuation (f / g0 ^ M) = 1

def SUnitsFinitelyGenerated₂ : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
  B.IsFunField ka' K → ∀ S' : Set (ValuationSubring K), S'.Finite →
  ∃ (t : ℕ) (h : Fin t → K), (∀ i, h i ≠ 0) ∧
    (∀ i, ∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S' → v.valuation (h i) = 1) ∧
    ∀ u : K, u ≠ 0 → (∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S' → v.valuation u = 1) →
      ∃ e : Fin t → ℤ, u = ∏ i, h i ^ e i

end SUnitKummerRepresentation
end G
end PadicSections
