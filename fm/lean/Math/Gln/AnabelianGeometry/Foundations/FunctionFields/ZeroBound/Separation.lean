import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Statement
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Incomparable
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.HighPowers

noncomputable section

namespace PadicSections
namespace H

open B

theorem placeSeparation_holds : PlaceSeparation := by
  intro K F _ _ _ hD S V
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert W0 S hW0 ih =>
    obtain ⟨y, hyV, hyS⟩ := ih
    by_cases hc : W0 = V ∨ 1 < W0.1.valuation y
    · refine ⟨y, hyV, fun W hW hWV => ?_⟩
      rcases Finset.mem_insert.1 hW with rfl | hW
      · rcases hc with h | h
        · exact absurd h hWV
        · exact h
      · exact hyS W hW hWV
    · push Not at hc
      obtain ⟨hne, hle⟩ := hc
      obtain ⟨z, hzV, hzW⟩ := exists_separating_two_places V W0 (Ne.symm hne) (hD V) (hD W0)
      have hall : ∀ᶠ r in Filter.atTop, ∀ W ∈ S, W ≠ V → 1 < W.1.valuation (y + z ^ r) :=
        (Filter.eventually_all_finset S
          (p := fun W r => W ≠ V → 1 < W.1.valuation (y + z ^ r))).2 fun W hW => by
          by_cases hWV : W = V
          · exact Filter.Eventually.of_forall fun _ h => absurd hWV h
          · exact (eventually_one_lt_valuation_add_pow W (hD W) (hyS W hW hWV) z).mono fun r hr _ => hr
      obtain ⟨r, hr1, hrS⟩ := ((Filter.eventually_ge_atTop 1).and hall).exists
      refine ⟨y + z ^ r, ?_, fun W hW hWV => ?_⟩
      · have hzr : V.1.valuation (z ^ r) < 1 := by
          rw [map_pow]; exact pow_lt_one₀ zero_le hzV (by omega)
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hyV hzr)
      · rcases Finset.mem_insert.1 hW with rfl | hW
        · have h1 : 1 < W.1.valuation (z ^ r) := by
            rw [map_pow]; exact one_lt_pow₀ hzW (by omega)
          rw [Valuation.map_add_eq_of_lt_right _ (lt_of_le_of_lt hle h1)]
          exact h1
        · exact hrS W hW hWV

end H
end PadicSections
