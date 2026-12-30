import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.KummerPowers

namespace PadicSections
namespace Y

theorem principalUnitsPowStable_holds : PrincipalUnitsPowStable := by
  intro q _ a N ha
  have hn : ‖a‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (a - 1) (1 : ℂ_[q])
    simp only [sub_add_cancel, norm_one] at h
    exact h.trans (max_le ha.le le_rfl)
  induction N with
  | zero => simp
  | succ N ih =>
    have e : a ^ (N + 1) - 1 = a * (a ^ N - 1) + (a - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ha)
    rw [norm_mul]
    calc ‖a‖ * ‖a ^ N - 1‖ ≤ 1 * ‖a ^ N - 1‖ := by gcongr
      _ < 1 := by rw [one_mul]; exact ih

theorem independenceStableUnderNatMul_holds : IndependenceStableUnderNatMul := by
  intro q _ d x N0 hN0 I hI
  have hne : (N0 : ℚ_[q]) ≠ 0 := by exact_mod_cast hN0.ne'
  let e := LinearEquiv.smulOfNeZero ℚ_[q] ℂ_[q] (N0 : ℚ_[q]) hne
  have h := hI.map' e.toLinearMap e.ker
  have hf : (fun i : I => (N0 : ℂ_[q]) * x i) = e.toLinearMap ∘ (fun i : I => x i) := by
    funext i
    simp only [e, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.smulOfNeZero_apply,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [hf]
  exact h

end Y
end PadicSections
