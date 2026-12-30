import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.CurveLevel

namespace PadicSections
namespace Y

theorem isometryCommutesWithPadicLog_holds : IsometryCommutesWithPadicLog := by
  intro q _ ψ Lg hψ hLg a ha
  have hiso : Isometry ψ := (AddMonoidHomClass.isometry_iff_norm ψ).mpr hψ
  have hψa : ‖ψ a - 1‖ < 1 := by
    rw [← map_one ψ, ← map_sub, hψ]; exact ha
  have h1 := (hLg a ha).map ψ hiso.continuous
  have h2 := hLg (ψ a) hψa
  have hfun : (⇑ψ ∘ fun n : ℕ => (-1 : ℂ_[q]) ^ n * (((n + 1 : ℕ) : ℂ_[q]))⁻¹ * (a - 1) ^ (n + 1))
      = fun n : ℕ => (-1 : ℂ_[q]) ^ n * (((n + 1 : ℕ) : ℂ_[q]))⁻¹ * (ψ a - 1) ^ (n + 1) := by
    funext n
    simp only [Function.comp_apply, map_mul, map_pow, map_neg, map_one, map_inv₀, map_natCast,
      map_sub]
  rw [hfun] at h1
  exact h2.unique h1

end Y
end PadicSections
