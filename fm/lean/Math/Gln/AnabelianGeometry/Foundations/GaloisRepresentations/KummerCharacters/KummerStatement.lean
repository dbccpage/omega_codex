import Mathlib

namespace PadicSections
namespace G

def KummerTheoryOrderDividing : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], IsAlgClosure L Ω →
  ∀ (r : ℕ), 1 ≤ r → ∀ ζ : L, IsPrimitiveRoot ζ r →
  ∀ χ : (Ω ≃ₐ[L] Ω) →* Multiplicative (ZMod r),
    (∃ s : Finset Ω, ∀ σ : Ω ≃ₐ[L] Ω, (∀ a ∈ s, σ a = a) → χ σ = 1) →
    ∃ w : Ω, w ≠ 0 ∧ w ^ r ∈ Set.range (algebraMap L Ω) ∧
      ∀ σ : Ω ≃ₐ[L] Ω, σ w = algebraMap L Ω ζ ^ (Multiplicative.toAdd (χ σ)).val * w

end G
end PadicSections
