import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open Filter Complex Polynomial
open scoped Classical Topology
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.RationalSeriesExtension

theorem uniq (a : ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hs : ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν => a ν * x ^ ν)
    (h0 : ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → ∑' ν, a ν * x ^ ν = 0) : ∀ ν, a ν = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℂ a with hpd
  have hr : (0 : ENNReal) < p.radius := by
    have h1 : Tendsto (fun n => ‖p n‖ * ((Real.toNNReal (ρ / 2) : NNReal) : ℝ) ^ n) atTop (𝓝 0) := by
      have := (hs ((ρ / 2 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)).tendsto_atTop_zero.norm
      simpa [hpd, FormalMultilinearSeries.ofScalars_norm, abs_of_pos hρ, Real.coe_toNNReal _ (half_pos hρ).le] using this
    refine lt_of_lt_of_le ?_ (p.le_radius_of_tendsto h1)
    rw [ENNReal.coe_pos, Real.toNNReal_pos]; exact half_pos hρ
  have hp := (p.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have hsum : ∀ x, p.sum x = ∑' ν, a ν * x ^ ν := fun x => by
    have := FormalMultilinearSeries.ofScalars_sum_eq a x
    simp only [smul_eq_mul] at this
    exact this
  rcases hp.analyticAt.eventually_eq_zero_or_eventually_ne_zero with h | h
  · have h2 := hp.eq_zero_of_eventually h
    have h3 : a = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 h2
    intro ν; rw [h3]; rfl
  · exfalso
    have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p.sum z = 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hρ)] with z hz hz2
      rw [hsum]; exact h0 z hz (by simpa using hz2)
    obtain ⟨z, hz1, hz2⟩ := (h.and h2).exists
    exact hz1 hz2

theorem hs_poly (R : ℂ[X]) (a : ℕ → ℂ) (x s : ℂ) (h : HasSum (fun ν => a ν * x ^ ν) s) :
    HasSum (fun ν => PowerSeries.coeff ν ((R : PowerSeries ℂ) * PowerSeries.mk a) * x ^ ν) (R.eval x * s) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.coe_add, add_mul, map_add, eval_add]; exact hp.add hq
  | monomial i r =>
    have e : ∀ ν, PowerSeries.coeff ν (((monomial i r : ℂ[X]) : PowerSeries ℂ) * PowerSeries.mk a) = r * (if i ≤ ν then a (ν - i) else 0) := by
      intro ν
      rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul']
      simp
    simp only [e]
    refine ((add_left_injective i).hasSum_iff ?_).1 ?_
    · intro ν hν
      have : ¬ i ≤ ν := fun h => hν ⟨ν - i, Nat.sub_add_cancel h⟩
      simp [this]
    · have := h.mul_left (r * x ^ i)
      rw [eval_monomial]
      have e2 : ((fun ν => (r * if i ≤ ν then a (ν - i) else 0) * x ^ ν) ∘ fun ν => ν + i) = fun ν => r * x ^ i * (a ν * x ^ ν) := by
        funext ν; simp [Function.comp, pow_add]; ring
      rw [e2]; exact this

theorem hs_fin (M : ℂ[X]) (x : ℂ) : HasSum (fun ν => M.coeff ν * x ^ ν) (M.eval x) := by
  rw [eval_eq_sum, Polynomial.sum]
  exact hasSum_sum_of_ne_finset_zero fun b hb => by rw [notMem_support_iff.1 hb, zero_mul]

theorem coef_of_eq (R M : ℂ[X]) (a : ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hs : ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν => a ν * x ^ ν)
    (h : ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → R.eval x * ∑' ν, a ν * x ^ ν = M.eval x) : (R : PowerSeries ℂ) * PowerSeries.mk a = (M : PowerSeries ℂ) := by
  have H : ∀ x : ℂ, ‖x‖ < ρ → HasSum (fun ν => (PowerSeries.coeff ν ((R : PowerSeries ℂ) * PowerSeries.mk a) - M.coeff ν) * x ^ ν)
      (R.eval x * (∑' ν, a ν * x ^ ν) - M.eval x) := fun x hx => by
    simp only [sub_mul]; exact (hs_poly R a x _ (hs x hx).hasSum).sub (hs_fin M x)
  ext ν
  rw [Polynomial.coeff_coe]
  exact sub_eq_zero.1 (uniq _ ρ hρ (fun x hx => (H x hx).summable) (fun x h0 hx => by rw [(H x hx).tsum_eq, h x h0 hx, sub_self]) ν)

theorem eq_of_coef (R M : ℂ[X]) (a : ℕ → ℂ) (h : (R : PowerSeries ℂ) * PowerSeries.mk a = (M : PowerSeries ℂ)) (x : ℂ)
    (hs : Summable fun ν => a ν * x ^ ν) : R.eval x * ∑' ν, a ν * x ^ ν = M.eval x := by
  have h1 := hs_poly R a x _ hs.hasSum
  rw [h] at h1
  simp only [Polynomial.coeff_coe] at h1
  exact h1.unique (hs_fin M x)

end GeneralLinearForms.Proofs₂.RationalSeriesExtension
