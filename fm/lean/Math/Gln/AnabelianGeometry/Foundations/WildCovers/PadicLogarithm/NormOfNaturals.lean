import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.CurveLevel

namespace PadicSections
namespace Y

theorem natNormIsPrimeInvPower_holds : NatNormIsPrimeInvPower := by
  intro q _ M hM
  refine ⟨padicValNat q M, ?_⟩
  have h1 : ((M : ℚ_[q]) : ℂ_[q]) = (M : ℂ_[q]) := by
    rw [show ((M : ℚ_[q]) : ℂ_[q]) = algebraMap ℚ_[q] ℂ_[q] (M : ℚ_[q]) from rfl, map_natCast]
  have hM' : (M : ℚ_[q]) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← h1, PadicComplex.norm_extends', Padic.norm_eq_zpow_neg_valuation hM',
    Padic.valuation_natCast]

end Y
end PadicSections
