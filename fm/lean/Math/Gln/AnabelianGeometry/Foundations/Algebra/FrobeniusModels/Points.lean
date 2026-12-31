import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace ModelConstruction

open KummerReductionSourceData

def PointsAsAlgebraHoms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K), IsMonogenicModelData k y Fs th → ∀ Q : ℕ, 1 ≤ Q →
    ∃ e : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) Q ≃
        {φ : Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} →ₐ[k] AlgebraicClosure k // ∀ z, φ z ^ Q = φ z},
      ∀ x z, (e x).1 z = (x : Σ v : ValuationSubring K,
        IsLocalRing.ResidueField v →+* AlgebraicClosure k).2 (resid (x : Σ v : ValuationSubring K,
          IsLocalRing.ResidueField v →+* AlgebraicClosure k).1 (z : K))

end ModelConstruction
end G
end PadicSections
