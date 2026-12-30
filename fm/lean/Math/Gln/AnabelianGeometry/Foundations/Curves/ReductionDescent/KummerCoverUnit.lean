import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.Defs
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.PlaceTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace G

open Polynomial PadicSections.B PadicSections.H

theorem exists_valuation_div_pow_eq_one {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F}
    {t g : F} (ht : IsUnif V t) {D : HDiv k F} (hD : IsDivOf k F g D) {l : ℕ}
    (hl : (l : ℤ) ∣ D V) : ∃ h : F, V.1.valuation (g / h ^ l) = 1 := by
  obtain ⟨m, hm⟩ := hl
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have ht0' : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  refine ⟨t ^ m, ?_⟩
  have hg := hD V t ht
  rw [map_div₀, hg, map_pow, map_zpow₀, hm, ← zpow_natCast, ← zpow_mul, mul_comm]
  exact div_self (zpow_ne_zero _ ht0)

end G
end PadicSections
