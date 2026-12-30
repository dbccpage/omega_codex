import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.PoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.ValuationBoundsIntegral

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem mem_riemannRochSpace_poleDivisor_iff_isIntegral {K F : Type} [Field K] [Field F] [Algebra K F]
    (hunif : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {x : F} (hx0 : x ≠ 0) {D : HDiv K F}
    (hD : IsDivOf K F x D) (m : ℕ) (z : F) :
    z ∈ LSp ((m : ℤ) • PoleDivisorPart D) ↔
      IsIntegral (Algebra.adjoin K ({x} : Set F)) z ∧
        IsIntegral (Algebra.adjoin K ({x⁻¹} : Set F)) (z * x⁻¹ ^ m) := by
  rw [CPMove_mem, inL_poleDivisor_iff_valuation_le hunif hD, valuation_le_iff_isIntegral_and_isIntegral_inv hx0]

end G
end PadicSections
