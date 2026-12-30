import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Basic
import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.ProductSpread
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.ExponentialMoments
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
namespace FiniteCoverTheory.DivisibilityMarkings
open Shtuka₂ FiniteCoverTheory.Flags MeasureTheory Real Set Filter Topology

namespace IsChartFlag
variable {S : System} {Ω : Type} [Finite Ω] [Nonempty Ω] {y : S.Flag Ω}

theorem mul_dist_clip_le_exp (h : IsChartFlag S y) {T : ℝ} (p : 0 ≤ T) :
    T * dist y (clip y (-(T * ‖y‖)) (T * ‖y‖)) ≤ 2 * ‖y‖ * exp (-T ^ 2 / 4) := by
  rcases eq_or_ne y 0 with rfl | n
  · simp [clip]
  have s := size_pos.2 n
  have q : 0 ≤ T / ‖y‖ := by positivity
  have g : Count.Gaussian (T ^ 2) ((T / ‖y‖ : ℝ) • y) := by
    obtain ⟨ι, _, r, c, k, e⟩ := h.dil (T / ‖y‖)
    refine ⟨_, ?_, e ▸ S.displ_zero_chart k c⟩
    simp [GaussianFoundations.Flag.norm_smul _ q, s.ne', sq_nonneg]
  have d := g.dist_clip_sq_le_of_gaussian (sq_nonneg T)
  have e := dist_dil_all (T / ‖y‖) y (clip y (-(T * ‖y‖)) (T * ‖y‖))
  rw [smul_clip_of_nonneg q, mul_neg, show T / ‖y‖ * (T * ‖y‖) = T ^ 2 by field_simp, max_eq_left q] at e
  rw [e, show 4 * exp (T ^ 2 / 2 - T ^ 2) = (2 * exp (-T ^ 2 / 4)) ^ 2 by rw [mul_pow, ← exp_nat_mul]; ring_nf] at d
  have := le_of_sq_le_sq d (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ s] at this
  linarith

theorem mul_dist_clip_le_norm_sq (h : IsChartFlag S y) {R : ℝ} (p : 0 ≤ R) : R * dist y (clip y (-R) R) ≤ 2 * ‖y‖ ^ 2 := by
  rcases eq_or_ne y 0 with rfl | n
  · simp [InCap.clip_eq_self_of_mem_Icc ⟨anchor_nonpos (neg_nonpos.2 p), anchor_nonneg p⟩]
  have s := size_pos.2 n
  have := (h.mul_dist_clip_le_exp (div_nonneg p s.le)).trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.2 (by linarith [sq_nonneg (R / ‖y‖)])))
  rw [div_mul_cancel₀ _ s.ne', div_mul_eq_mul_div, div_le_iff₀ s] at this
  linarith

end IsChartFlag

namespace Tail
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

theorem le_integral_call {s : ℝ} (p : 0 < s) (t : ℝ) :
    s ^ 2 / 4 * (1 - cos (2 / s * t)) ≤ ∫ u in Ioc 0 s, max (|t| - u) 0 := by
  have m : 0 ≤ min |t| s := by positivity
  have c : Continuous fun u => max (|t| - u) 0 := by fun_prop
  calc _ ≤ min |t| s ^ 2 / 2 := by
        rcases le_total |t| s with h | h
        · have := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := 2 / s * t)) (sq_nonneg s)
          rw [show s ^ 2 * (1 - (2 / s * t) ^ 2 / 2) = s ^ 2 - 2 * t ^ 2 by field_simp] at this
          rw [min_eq_left h, sq_abs]; linarith
        · rw [min_eq_right h]; nlinarith [neg_one_le_cos (2 / s * t), sq_nonneg s]
    _ = ∫ u in 0..min |t| s, min |t| s - u := by simp [intervalIntegral.integral_comp_sub_left fun x => x]
    _ ≤ ∫ u in 0..min |t| s, max (|t| - u) 0 := intervalIntegral.integral_mono m
        (Continuous.intervalIntegrable (by fun_prop) ..) (c.intervalIntegrable ..) fun u => le_max_of_le_left (by simp)
    _ ≤ _ := (intervalIntegral.integral_mono_interval le_rfl m (min_le_right ..) (.of_forall fun _ => le_max_right ..)
        (c.intervalIntegrable ..)).trans_eq (intervalIntegral.integral_of_le p.le)

theorem dist_clamp_le (one : GaussianFoundations.rk (⊤ : L) = 1) {y z : GaussianFoundations.Flag L} {ν} (h : Spreads ν y z) {s : ℝ} (p : 0 < s) :
    dist z (FiniteCoverTheory.Flags.clamp y z s) ^ 2 ≤ dist y z ^ 2 - s ^ 2 / 2 * (1 - (charFun ν (2 / s)).re) := by
  have := h.prob
  have i := h.int
  have j : Integrable (Function.uncurry fun u t : ℝ => max (|t| - u) 0) ((volume.restrict (Ioc 0 s)).prod ν) :=
    ((i.abs.comp_snd _).sub (Integrable.comp_fst (continuous_id.integrableOn_Ioc (μ := volume)) _)).pos_part
  have c : Integrable (fun t => cos (2 / s * t)) ν := .of_bound (by fun_prop) 1 (.of_forall fun _ => abs_cos_le_one _)
  have l := integral_mono (((integrable_const 1).sub c).const_mul _) j.integral_prod_right (le_integral_call p)
  have r : (charFun ν (2 / s)).re = ∫ t, cos (2 / s * t) ∂ν := by
    simp only [charFun_apply_real, ← Complex.ofReal_mul, ← Complex.exp_ofReal_mul_I_re]
    exact (integral_re (.of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le))).symm
  simp only [Pi.sub_apply, Function.uncurry_apply_pair] at l
  rw [integral_const_mul, integral_sub (integrable_const 1) c, ← r, ← integral_integral_swap j] at l
  have k (a) : IntegrableOn (fun u => GaussianFoundations.Flag.excess z y u + GaussianFoundations.Flag.excess y z u) (Ioi a) := (integrableOn_call y z a).add (integrableOn_call z y a)
  replace l := l.trans (setIntegral_mono_on j.integral_prod_left ((k 0).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    fun u m => h.le_calls one m.1.le)
  simp only [integral_const, probReal_univ, one_smul, ← intervalIntegral.integral_of_le p.le] at l
  linarith [intervalIntegral.integral_interval_add_Ioi (k 0) (k s), FiniteCoverTheory.Flags.dist_sq_eq_calls y z, FiniteCoverTheory.Flags.dist_sq_clamp y z p.le]

theorem exists_pow {ν : Measure ℝ} [IsProbabilityMeasure ν] (i : Integrable (fun t => t ^ 2) ν) (m : ∫ t, t ∂ν = 0) {σ : ℝ}
    (v : ∫ t, t ^ 2 ∂ν = σ ^ 2) (a : ℝ) {b : ℝ} (h : exp (-(σ * a) ^ 2 / 2) < b) :
    ∃ k : ℕ, (charFun ν (a / √(2 ^ k)) ^ 2 ^ k).re ≤ b := by
  rcases eq_or_ne σ 0 with rfl | n
  · have z := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg t) i).1 (by simpa using v)
    have : charFun ν a = 1 := (charFun_apply_real a).trans ((integral_congr_ae (g := fun _ => 1)
      (z.mono fun t e => by simp [show t = 0 by simpa using e])).trans (by simp))
    exact ⟨0, by simpa [this] using h.le⟩
  have t := ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow (P := ν) (X := fun t => σ⁻¹ * t) (by fun_prop)
    (by rw [integral_const_mul, m, mul_zero]) (by simp [mul_pow, integral_const_mul, v, n]) (σ * a)
  obtain ⟨k, l⟩ := (((Complex.continuous_re.tendsto _).comp (t.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))).eventually_le_const
    (u := b) (by rw [← Complex.exp_ofReal_re] at h; simpa using h)).exists
  refine ⟨k, le_of_eq_of_le ?_ l⟩
  simp only [Function.comp_apply, charFun_map_mul]
  congr 3; push_cast; field_simp

end Tail
end FiniteCoverTheory.DivisibilityMarkings
