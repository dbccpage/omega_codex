import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.PointsStatement

noncomputable section

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

open GenusZeroPrimeToP

def GeometricFixedHasPowerInCompositum : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ r : HE.Cl K, (∀ g : HE.GK K, FixesConstants₂ p g → g r = r) →
      ∃ N : ℕ, r ^ (p ^ N) ∈ ConstantFieldCompositum₃ ka' K

def InfinitelyDivisibleIsConstant : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ d0 : ℕ, 0 < d0 → ∀ t : HE.Cl K, t ∈ ConstantFieldCompositum₃ ka' K → t ≠ 0 →
    (∀ D : ℕ, 0 < D → d0 ∣ D → ∃ (r : HE.Cl K) (N : ℕ), r ^ (p ^ D - 1) = t ∧ r ^ (p ^ N) ∈ ConstantFieldCompositum₃ ka' K) →
    t ∈ HE.kSet (K := K) p

def CrossedMapCoboundaryOfFrobenius : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ D : ℕ, 0 < D → ∀ c : HE.GK K → HE.Cl K, (∀ g, c g ^ (p ^ D - 1) = 1) →
    (∀ g h, c (g * h) = c g * g (c h)) →
    (∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ g, ∀ h ∈ N, c (g * h) = c g) →
    (∀ g, FixesConstants₂ p g → c g = 1) → (∃ (u : ValuationSubring (HE.Cl K)) (g : HE.GK K), HE.Fr p g u D) → (∀ (u : ValuationSubring (HE.Cl K)) g, HE.Fr p g u D → c g = 1) →
    ∃ ζ : HE.Cl K, ζ ^ (p ^ D - 1) = 1 ∧ ∀ g : HE.GK K, c g = g ζ / ζ

end CrossedMapsToPoints
end G
end PadicSections
