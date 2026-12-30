import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.SimultaneousReturn

open Filter Topology

namespace PadicSections
namespace G
namespace UnitCirclePowerSums

theorem card_mul_three_quarters_le_sum_re (t : Multiset ℂ) (ht : ∀ u ∈ t, ‖u - 1‖ < 1 / 4) :
    (Multiset.card t : ℝ) * (3 / 4) ≤ t.sum.re := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := ht a (Multiset.mem_cons_self a t)
    have ih' := ih (fun c hc => ht c (Multiset.mem_cons_of_mem hc))
    have h1 : |(a - 1).re| ≤ ‖a - 1‖ := Complex.abs_re_le_norm _
    have h2 : (a - 1).re = a.re - 1 := by simp
    rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons]
    push_cast
    have := (abs_le.mp h1).1
    linarith

theorem im_ne_zero_of_norm_one (u : ℂ) (h1 : ‖u‖ = 1) (hp : u ≠ 1) (hm : u ≠ -1) : u.im ≠ 0 := by
  intro him
  have hn : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, h1]; norm_num
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
  have : u.re = 1 ∨ u.re = -1 := by
    have : (u.re - 1) * (u.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact hp (Complex.ext (by simp [h]) (by simp [him]))
  · exact hm (Complex.ext (by simp [h]) (by simp [him]))

theorem not_tendsto_pow_im_zero (u : ℂ) (h1 : ‖u‖ = 1) (hi : u.im ≠ 0)
    (ht : Tendsto (fun m : ℕ => (u ^ m).im) atTop (𝓝 0)) : False := by
  have hsh : Tendsto (fun m : ℕ => (u ^ (m + 1)).im) atTop (𝓝 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hre : Tendsto (fun m : ℕ => (u ^ m).re) atTop (𝓝 0) := by
    have e : ∀ m : ℕ, (u ^ m).re = ((u ^ (m + 1)).im - (u ^ m).im * u.re) / u.im := by
      intro m
      rw [pow_succ, Complex.mul_im]
      field_simp
      ring
    have := (hsh.sub (ht.mul_const u.re)).div_const u.im
    simp only [zero_mul, sub_zero, zero_div] at this
    exact this.congr (fun m => (e m).symm)
  have hsq := (hre.mul hre).add (ht.mul ht)
  simp only [mul_zero, add_zero] at hsq
  have hc : ∀ m : ℕ, (u ^ m).re * (u ^ m).re + (u ^ m).im * (u ^ m).im = 1 := by
    intro m
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_pow, h1]; simp
  have : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := hsq.congr hc
  have := tendsto_nhds_unique this tendsto_const_nhds
  norm_num at this

end UnitCirclePowerSums
end G
end PadicSections
