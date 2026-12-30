import Mathlib

namespace AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]

def spectralNormIntermediateFieldEq : Prop :=
  ∀ (F : Subfield ℂ_[p]), IsClosed (F : Set ℂ_[p]) →
    ∀ (E : IntermediateField F ℂ_[p]) [Algebra.IsAlgebraic F E] (x : E),
      spectralNorm F E x = ‖(x : ℂ_[p])‖

def spectralNormEmbeddingEq : Prop :=
  ∀ (F : Subfield ℂ_[p]), IsClosed (F : Set ℂ_[p]) →
    ∀ (E : Type u) [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (ι : E →ₐ[F] ℂ_[p]) (x : E),
      spectralNorm F E x = ‖ι x‖

def finiteIntermediateFieldClosed : Prop :=
  ∀ (F : Subfield ℂ_[p]), IsClosed (F : Set ℂ_[p]) →
    ∀ (E : IntermediateField F ℂ_[p]) [FiniteDimensional F E], IsClosed (E : Set ℂ_[p])

def axLemmaMinpolyRoots : Prop :=
  ∀ (F0 : Subfield ℂ_[p]), IsClosed (F0 : Set ℂ_[p]) →
    ∀ (F : IntermediateField F0 ℂ_[p]), FiniteDimensional F0 F →
      ∀ (y : ℂ_[p]) (ε : ℝ), IsIntegral F y →
        (∀ z : ℂ_[p], Polynomial.aeval z (minpoly F y) = 0 → ‖z - y‖ ≤ ε) →
        ∃ x ∈ F, ‖y - x‖ ≤ (p : ℝ) ^ 2 * ε

end AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms
