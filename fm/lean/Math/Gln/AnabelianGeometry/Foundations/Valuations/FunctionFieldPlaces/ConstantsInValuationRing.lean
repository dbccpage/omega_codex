import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Main

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem constantsMemValuationRing_holds : ConstantsMemValuationRing := by
  intro ka K _ _ _ _ s c
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨n, hn, hu⟩ := (isOfFinOrder_of_finite (Units.mk0 c hc)).exists_pow_eq_one
  have hcn : c ^ n = 1 := by
    have := congrArg (fun u : kaˣ => (u : ka)) hu
    simpa using this
  rw [← s.valuation_le_one_iff]
  by_contra h
  push Not at h
  have h2 := one_lt_pow' h hn.ne'
  rw [← map_pow, ← map_pow, hcn, map_one, map_one] at h2
  exact lt_irrefl _ h2

end FunctionFieldLFunctionRoots
end G
end PadicSections
