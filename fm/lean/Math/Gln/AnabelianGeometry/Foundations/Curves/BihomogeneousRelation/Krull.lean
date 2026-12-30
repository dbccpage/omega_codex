import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.KrullSaturation

namespace PadicSections
namespace G

theorem e2Krull_holds : PadicSections.G.E2Krull := by
  intro K₁ _ I de H _hde hH hdiv hle
  have hne : Ideal.span {H} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hH.not_isUnit
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {H}) hne
  rw [eq_bot_iff, ← hbot]
  exact le_iInf (fun m => sat_le_pow I de H hdiv hle m)

end G
end PadicSections
