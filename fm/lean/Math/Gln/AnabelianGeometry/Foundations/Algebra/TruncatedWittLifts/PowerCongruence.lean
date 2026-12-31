import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PowerCongruence

namespace PadicSections
namespace G
namespace PowerCongruence

theorem power_congruence_holds : PadicSections.G.StableImageTrace.PowCong := by
  intro R _ p _hp a b hab κ hκ
  obtain ⟨c, hc⟩ := hab
  have h : (p : R) ∣ a - b := ⟨c, hc⟩
  obtain ⟨d, hd⟩ := dvd_sub_pow_of_dvd_sub h (κ - 1)
  refine ⟨d, ?_⟩
  rw [hd, Nat.sub_add_cancel hκ]

end PowerCongruence
end G
end PadicSections
