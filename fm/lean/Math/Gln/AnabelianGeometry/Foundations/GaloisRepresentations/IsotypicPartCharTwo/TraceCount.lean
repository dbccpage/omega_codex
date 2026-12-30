import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.FixedPointSystem
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Weight

noncomputable section

namespace PadicSections
namespace G

open Classical in
theorem isotypic_trace_of_kloostermanFixedPointCount {F E : Type} [Field F] [Fintype F] [Field E] [CharZero E]
    (χ : F → AlgebraicClosure ℚ) (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (θ : ShiftScaleGroup 2 F → E) (hθ : ∀ h, algebraMap E (AlgebraicClosure E) (θ h) = ι (KloostermanWeight χ h))
    (a₀ : F) (m : ℕ) (α β : AlgebraicClosure ℚ)
    (hcnt : (∑ h : ShiftScaleGroup 2 F, KloostermanWeight χ h *
        (((Fintype.card F ^ m : ℕ) : AlgebraicClosure ℚ) - 1 - (KloostermanFixedPointCount a₀ m h : AlgebraicClosure ℚ))) /
        ((2 * (Fintype.card F - 1) : ℕ) : AlgebraicClosure ℚ) = α ^ m + β ^ m)
    (tr : ShiftScaleGroup 2 F → E)
    (htr : ∀ h, tr h = ((Fintype.card F ^ m : ℕ) : E) - 1 - (KloostermanFixedPointCount a₀ m h : E)) :
    algebraMap E (AlgebraicClosure E)
        ((Fintype.card (ShiftScaleGroup 2 F) : E)⁻¹ * ∑ h, θ h * tr h) = ι α ^ m + ι β ^ m := by
  rw [← map_pow, ← map_pow, ← map_add, ← hcnt, card_shiftScaleGroup 2]
  simp only [map_mul, map_inv₀, map_sum, map_div₀, hθ, htr, map_sub, map_natCast, map_one]
  rw [div_eq_inv_mul]

end G
end PadicSections
