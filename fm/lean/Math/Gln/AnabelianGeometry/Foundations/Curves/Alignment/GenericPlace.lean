import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Alignment.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FixedElementsStatement

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Classical

def degreeBelowDvdDegreeAbove : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K K1 : Type) [Field K] [Field K1] [Algebra K K1] (ι : HE.Cl K1 ≃ₐ[K] HE.Cl K)
    (u1 : ValuationSubring (HE.Cl K1)) (d d' : ℕ), HE.DegIs p u1 d →
    HE.DegIs p (u1.comap ι.toRingEquiv.symm.toRingHom) d' → d' ∣ d

def boundedFibersConstantExtension : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka1 K1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Field K1] [Algebra ka1 K1],
    B.IsFunField ka1 K1 → ∀ t : HE.Cl K1, t ∈ ConstantFieldCompositum₃ ka1 K1 → t ∉ HE.kSet (K := K1) p →
    ∃ D : ℕ, ∀ (w : HR.kF (K := K1) p) (X : Finset (ValuationSubring (HE.Cl K1))),
      Set.InjOn (CrossedMapsToPoints.placeBelowCompositum₂ ka1) (X : Set (ValuationSubring (HE.Cl K1))) →
      (∀ u ∈ X, u ≠ ⊤ ∧ u.valuation (t - (w : HE.Cl K1)) < 1) → X.card ≤ D

def boundedFibersFixedElement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka1 K1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Field K1] [Algebra ka1 K1],
    B.IsFunField ka1 K1 → ∀ y : HE.Cl K1, (∀ g : HE.GK K1, GenusZeroPrimeToP.FixesConstants₂ p g → g y = y) →
    y ∉ HE.kSet (K := K1) p →
    ∃ D : ℕ, ∀ (w : HR.kF (K := K1) p) (X : Finset (ValuationSubring (HE.Cl K1))),
      (X : Set (ValuationSubring (HE.Cl K1))).Pairwise (geometricallyDistinctPlaces p) →
      (∀ u ∈ X, u ≠ ⊤ ∧ u.valuation (y - (w : HE.Cl K1)) < 1) → X.card ≤ D

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
