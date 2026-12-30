import Mathlib
set_option autoImplicit false
noncomputable section
open Polynomial Finset
namespace ArtinGaloisProofs.a5_x3

def reversalAt (p : ℂ[X]) (u : ℂ) (N : ℕ) : ℂ[X] :=
  ∑ k ∈ range (N + 1), C (p.coeff k * u ^ k) * X ^ (N - k)

theorem eval_div_mul_pow_eq_eval_reversalAt (p : ℂ[X]) (u : ℂ) (N : ℕ) (hN : p.natDegree ≤ N) (x : ℂ) (hx : x ≠ 0) :
    p.eval (u / x) * x ^ N = (reversalAt p u N).eval x := by
  rw [eval_eq_sum_range' (n := N + 1) (by omega), reversalAt, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := by simp at hk; omega
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have : x ^ N = x ^ k * x ^ (N - k) := by rw [← pow_add]; congr 1; omega
  rw [this, div_pow]
  field_simp

theorem reversalAt_ne_zero (p : ℂ[X]) (u : ℂ) (N : ℕ) (hN : p.natDegree ≤ N) (hp : p ≠ 0) (hu : u ≠ 0) :
    reversalAt p u N ≠ 0 := by
  intro h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  have key : ∀ y : ℂ, y ≠ 0 → p.IsRoot y := by
    intro y hy
    have hx : u / y ≠ 0 := div_ne_zero hu hy
    have := eval_div_mul_pow_eq_eval_reversalAt p u N hN (u / y) hx
    rw [h, eval_zero] at this
    have e : u / (u / y) = y := by field_simp
    rw [e] at this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hx)
  exact (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun y hy => key y hy


open Filter Topology in
theorem ps_ident (cf : ℕ → ℂ) (R : ℝ) (hR : 0 < R) (P Qp : ℂ[X])
    (hs : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → Summable fun n => cf n * z ^ n)
    (hid : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (∑' n, cf n * z ^ n) * P.eval z = Qp.eval z) :
    ∀ z : ℂ, ‖z‖ < R → (∑' n, cf n * z ^ n) * P.eval z = Qp.eval z := by
  set p := FormalMultilinearSeries.ofScalars ℂ cf with hp
  have hrad : ∀ t : NNReal, (t : ℝ) < R → (t : ENNReal) ≤ p.radius := by
    intro t ht
    rcases eq_or_lt_of_le t.2 with h0 | h0
    · have : t = 0 := by ext; exact h0.symm
      simp [this]
    have hsum := hs (t : ℂ) (by simpa using h0) (by simpa using ht)
    have ht0 : Tendsto (fun n => ‖cf n * (t : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa using hsum.tendsto_atTop_zero.norm
    obtain ⟨C, hC⟩ := ht0.bddAbove_range
    refine p.le_radius_of_bound C fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm]
    have := hC ⟨n, rfl⟩
    simpa [norm_mul, norm_pow] using this
  have hpos : 0 < p.radius := by
    have := hrad (R / 2).toNNReal (by rw [Real.coe_toNNReal _ (by positivity)]; linarith)
    exact lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (by positivity))) this
  have hsumeq : ∀ z : ℂ, p.sum z = ∑' n, cf n * z ^ n := fun z => by
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) cf z
    simpa [FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using this
  have han : AnalyticOnNhd ℂ (fun z => p.sum z * P.eval z) (Metric.ball 0 R) := by
    intro z hz
    have hz' : ‖z‖ < R := by simpa using hz
    have hin : z ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      have := hrad ((‖z‖ + R) / 2).toNNReal (by rw [Real.coe_toNNReal _ (by positivity)]; linarith)
      refine lt_of_lt_of_le ?_ this
      rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
      simp; linarith
    exact ((p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem hin).mul
      ((Polynomial.differentiable P).analyticAt z)
  have hg : AnalyticOnNhd ℂ (fun z => Qp.eval z) (Metric.ball 0 R) :=
    fun z _ => (Polynomial.differentiable Qp).analyticAt z
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p.sum z * P.eval z = Qp.eval z := by
    filter_upwards [hid] with z hz
    rw [hsumeq]; exact hz
  have heq := han.eqOn_of_preconnected_of_frequently_eq hg (convex_ball (0 : ℂ) R).isPreconnected
    (Metric.mem_ball_self hR) hev.frequently
  intro z hz
  have := heq (show z ∈ Metric.ball (0 : ℂ) R by simpa using hz)
  simpa [hsumeq] using this

end ArtinGaloisProofs.a5_x3
