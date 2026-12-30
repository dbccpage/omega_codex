import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UniformiserRoot.OnePlace

noncomputable section

namespace PadicSections
namespace G

open B

open RootStabilizerLayer in
theorem exists_root_of_parameter_up_to_unit : existsRootOfParameterUpToUnit := by
  intro k L A _ _ _ _ _ l b S hT W hWS V hW t ht
  obtain ⟨V0, hV0S, hV0⟩ := hWS
  have hVV : V = V0 := Subtype.ext (hW.symm.trans hV0)
  subst hVV
  by_cases h2 : ∃ V' ∈ S, V' ≠ V
  · obtain ⟨V', hV'S, hne⟩ := h2
    exact TwoPlaceKummerRoot.two hT b W V V' hV0S hV'S hne.symm hW t ht
  · push Not at h2
    have hS : S = {V} := Set.eq_singleton_iff_unique_mem.2 ⟨hV0S, h2⟩
    have hg1 : ∀ g : ℤ, B.IsGenus k L g → 1 ≤ g := by
      intro g hg
      have := hT.2.2.2.2.2.2.2.2 g hg
      rw [hS, Set.ncard_singleton] at this
      push_cast at this
      omega
    exact one hT hg1 b W V hV0S hW t ht
end G
end PadicSections

end
