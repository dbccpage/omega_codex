import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.PowerSumContradiction

open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

open PadicSections.G.PowerSumRecurrence PadicSections.G.UnitDiscPowerSums

private theorem power_sum_eq_scale_mul (s : Multiset ℂ) (R : ℝ) (hR : R ≠ 0) (d : ℕ) :
    (s.map fun b => b ^ d).sum = (R : ℂ) ^ d * ((s.map fun b : ℂ => b / (R : ℂ)).map fun u => u ^ d).sum := by
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  simp only [Function.comp, div_pow]
  field_simp

private theorem count_eq_re_and_power_sum_im_eq_zero (Q : ℕ) (s : Multiset ℂ) (N : ℕ → ℕ)
    (hN : ∀ m : ℕ, 1 ≤ m → ((N m : ℕ) : ℂ) = (Q : ℂ) ^ m + 1 - (s.map fun b => b ^ m).sum)
    (m : ℕ) (hm : 1 ≤ m) :
    (N m : ℝ) = (Q : ℝ) ^ m + 1 - ((s.map fun b => b ^ m).sum).re ∧
      ((s.map fun b => b ^ m).sum).im = 0 := by
  have h' : ((N m : ℕ) : ℂ) = (((Q ^ m + 1 : ℕ)) : ℂ) - (s.map fun b => b ^ m).sum := by
    rw [hN m hm]; push_cast; ring
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im] at hre him
  push_cast at hre
  exact ⟨hre, by linarith⟩

theorem chebotarev_power_sum_estimate_holds : PowerSumCountGrowth := by
  intro Q s N hQ hb hN
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hall : ∀ b ∈ s, ‖b‖ < Q := by
    by_contra hc
    simp only [not_forall, not_lt] at hc
    obtain ⟨b1, hb1s, hb1⟩ := hc
    have hs0 : s ≠ 0 := by rintro rfl; simp at hb1s
    obtain ⟨b0, hb0s, hmax⟩ := Multiset.exists_max_image (fun b : ℂ => ‖b‖) hs0
    set R := ‖b0‖ with hRdef
    have hQR : (Q : ℝ) ≤ R := le_trans hb1 (hmax b1 hb1s)
    have hR0 : 0 < R := lt_of_lt_of_le hQ0 hQR
    have hR2 : (2 : ℝ) ≤ R := le_trans (by exact_mod_cast hQ) hQR
    have hnR : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    apply power_sum_unit_disc_contradiction (s.map fun b : ℂ => b / (R : ℂ)) (Q / R) (1 / R) (by positivity)
      ((div_le_one hR0).mpr hQR) (by positivity) (by rw [div_lt_one hR0]; linarith)
    · intro u hu
      obtain ⟨b, hbs, rfl⟩ := Multiset.mem_map.mp hu
      rw [norm_div, hnR, div_le_one hR0]
      exact hmax b hbs
    · refine ⟨b0 / (R : ℂ), Multiset.mem_map_of_mem _ hb0s, ?_⟩
      rw [norm_div, hnR, div_self hR0.ne']
    · intro d hd
      obtain ⟨hre, -⟩ := count_eq_re_and_power_sum_im_eq_zero Q s N hN d hd
      rw [power_sum_eq_scale_mul s R hR0.ne' d, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hre
      have hNd : (0 : ℝ) ≤ N d := Nat.cast_nonneg _
      have hRd : 0 < R ^ d := pow_pos hR0 d
      rw [div_pow, div_pow, one_pow, ← add_div, le_div_iff₀ hRd]
      nlinarith
    · intro d hd
      obtain ⟨-, him⟩ := count_eq_re_and_power_sum_im_eq_zero Q s N hN d hd
      rw [power_sum_eq_scale_mul s R hR0.ne' d, ← Complex.ofReal_pow, Complex.im_ofReal_mul] at him
      rcases mul_eq_zero.mp him with h | h
      · exact absurd h (pow_pos hR0 d).ne'
      · exact h
    · intro hρ u hu
      have hRQ : R = Q := by
        have := hρ; rw [div_eq_one_iff_eq hR0.ne'] at this; exact this.symm
      obtain ⟨b, hbs, rfl⟩ := Multiset.mem_map.mp hu
      have hRc : (R : ℂ) = (Q : ℂ) := by rw [hRQ]; simp
      have hRc0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
      obtain ⟨hb1', hb2'⟩ := hb b hbs
      constructor
      · intro h; rw [div_eq_one_iff_eq hRc0, hRc] at h; exact hb1' h
      · intro h; rw [div_eq_iff hRc0, hRc] at h; exact hb2' (by rw [h]; ring)
  have hT := power_sum_tendsto_zero (s.map fun b => b / (Q : ℝ)) (by
    intro u hu
    obtain ⟨b, hbs, rfl⟩ := Multiset.mem_map.mp hu
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, div_lt_one hQ0]
    exact hall b hbs)
  obtain ⟨M, hM⟩ := ((hT.norm).eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 / 2 by norm_num))).exists_forall_of_atTop
  refine ⟨max M 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hTm := hM m (le_trans (le_max_left _ _) hm)
  obtain ⟨hre, -⟩ := count_eq_re_and_power_sum_im_eq_zero Q s N hN m hm1
  rw [power_sum_eq_scale_mul s (Q : ℝ) hQ0.ne' m, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hre
  have h1 := Complex.abs_re_le_norm (((s.map fun b => b / ((Q : ℝ) : ℂ)).map fun u => u ^ m).sum)
  have h2 := (abs_le.mp h1).2
  have hQm : 0 < (Q : ℝ) ^ m := pow_pos hQ0 m
  have key : ((Q ^ m : ℕ) : ℝ) ≤ ((2 * N m : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast key

end FunctionFieldChebotarev
end G
end PadicSections
