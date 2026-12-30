import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma

universe u v

def axLemmaFiniteNormal : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [Normal F E]
    (p : ℕ), p.Prime → ‖(p : F)‖ = (p : ℝ)⁻¹ →
    ∀ (x : E) (ε : ℝ), (∀ σ : E ≃ₐ[F] E, spectralNorm F E (σ x - x) ≤ ε) →
      ∃ y : F, spectralNorm F E (x - algebraMap F E y) ≤ (p : ℝ) ^ 2 * ε

end AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma
