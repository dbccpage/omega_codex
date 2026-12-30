import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.PowerSums

namespace PadicSections
namespace G

theorem root_bound_of_power_sum_bound : RootBoundOfPowerSumBound := by
  intro Q hQ zs a ha C h z hz
  set R := Real.sqrt Q with hR
  have hRpos : 0 < R := Real.sqrt_pos.mpr hQ
  have hRc : ((R : ℂ)) ≠ 0 := by exact_mod_cast hRpos.ne'
  set ws := zs.map (fun z => z ^ a * ((R : ℂ) ^ a)⁻¹) with hws
  have hsum : ∀ j : ℕ, (ws.map (· ^ j)).sum = (zs.map (· ^ (a * j))).sum * ((R : ℂ) ^ (a * j))⁻¹ := by
    intro j
    rw [hws, Multiset.map_map, ← Multiset.sum_map_mul_right]
    congr 1
    apply Multiset.map_congr rfl
    intro u _
    simp only [Function.comp, mul_pow, inv_pow, ← pow_mul]
  have hb : ∀ j : ℕ, 1 ≤ j → ‖(ws.map (· ^ j)).sum‖ ≤ C := by
    intro j hj
    rw [hsum, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hRpos]
    have hp : 0 < R ^ (a * j) := pow_pos hRpos _
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    exact h j hj
  have hw := norm_le_one_of_powerSum_bounded ws C hb (z ^ a * ((R : ℂ) ^ a)⁻¹) (Multiset.mem_map_of_mem _ hz)
  rw [norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hRpos] at hw
  have hp : 0 < R ^ a := pow_pos hRpos _
  rw [← div_eq_mul_inv, div_le_one hp] at hw
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hRpos.le (by omega)).mp hw

end G
end PadicSections
