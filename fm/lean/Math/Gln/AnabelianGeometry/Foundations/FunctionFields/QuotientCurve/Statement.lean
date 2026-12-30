import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace

noncomputable section

namespace PadicSections
namespace H

open PadicSections.B

def TateModuleFixedPartQuotient : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K FY F' : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field FY]
    [Field F'] [Algebra K FY] [Algebra K F'] [Algebra F' FY] [IsScalarTower K F' FY],
    Algebra.IsAlgebraic ℚ K → IsFunField K FY → IsFunField K F' → ∀ (σ : ConstantPreservingAut₃ K FY) (h g' g : ℕ), 0 < h → σ.σ ^ h = 1 →
    (∀ c : K, σ.σ (algebraMap K FY c) = algebraMap K FY c) →
    (∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f) → IsGenus K F' (g' : ℤ) →
    ∀ (φ : TateMod K FY p ≃+ (Fin g × Bool → ℤ_[p])) (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
      IsTateBasis p φ → ActsBy p φ σ M →
      Module.finrank (PadicAlgCl p) (LinearMap.ker (Matrix.toLin' (PadicAlgClMatrix M) - 1)) = 2 * g'

end H
end PadicSections
