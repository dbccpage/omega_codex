import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerProducts.LogarithmSummability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductLogarithm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerProductExponential

theorem eul_diff (a : Multiset ℂ) : Differentiable ℂ (eulerFactorPolynomial a) := by
  induction a using Multiset.induction_on with
  | empty =>
    have : eulerFactorPolynomial (0 : Multiset ℂ) = fun _ => 1 := by funext X; simp [eulerFactorPolynomial]
    rw [this]; exact differentiable_const _
  | cons z a ih =>
    have : eulerFactorPolynomial (z ::ₘ a) = fun X => (1 - z * X) * eulerFactorPolynomial a X := by funext X; simp [eulerFactorPolynomial]
    rw [this]; exact ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).mul ih

theorem eul_inv_zero (a : Multiset ℂ) (z : ℂ) (hz : z ∈ a) (h0 : z ≠ 0) : eulerFactorPolynomial a z⁻¹ = 0 := by
  unfold eulerFactorPolynomial
  refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z, hz, ?_⟩)
  rw [mul_inv_cancel₀ h0, sub_self]

theorem norm_mul_le_one_of_summable_powerSum (a : Multiset ℂ) (r : ℝ) (hr : 0 < r)
    (hs : Summable fun j : ℕ+ => ‖(a.map (· ^ (j : ℕ))).sum‖ / (j : ℕ) * r ^ (j : ℕ)) : ∀ z ∈ a, ‖z‖ * r ≤ 1 := by
  set F : ℕ+ → ℂ → ℂ := fun j X => (a.map (· ^ (j : ℕ))).sum * X ^ (j : ℕ) / ((j : ℕ) : ℂ) with hF
  set D : Set ℂ := Metric.ball (0 : ℂ) r with hD
  have hf : DifferentiableOn ℂ (fun X => ∑' j, F j X) D := by
    refine differentiableOn_tsum_of_summable_norm hs (fun j => ?_) Metric.isOpen_ball (fun j X hX => ?_)
    · exact (((differentiable_const _).mul (differentiable_id.pow _)).div_const _).differentiableOn
    · have hX : ‖X‖ ≤ r := by
        rw [hD, Metric.mem_ball, dist_zero_right] at hX; exact hX.le
      simp only [hF, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      rw [div_mul_eq_mul_div]
      gcongr
  have hG : AnalyticOnNhd ℂ (fun X => Complex.exp (∑' j, F j X) * eulerFactorPolynomial a X) D :=
    (hf.cexp.mul (eul_diff a).differentiableOn).analyticOnNhd Metric.isOpen_ball
  have hev : (fun X => Complex.exp (∑' j, F j X) * eulerFactorPolynomial a X) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
    have h1 : ∀ᶠ X in 𝓝 (0 : ℂ), ∀ z ∈ a.toFinset, ‖z * X‖ < 1 := by
      rw [Filter.eventually_all_finset]
      intro z _
      have hc : Continuous fun X : ℂ => ‖z * X‖ := (continuous_const.mul continuous_id).norm
      exact (isOpen_lt hc continuous_const).mem_nhds (by simp)
    filter_upwards [h1] with X hX
    have hX' : ∀ z ∈ a, ‖z * X‖ < 1 := fun z hz => hX z (Multiset.mem_toFinset.mpr hz)
    have e1 : ∑' j, F j X = -(a.map fun z => Complex.log (1 - z * X)).sum := (locSum a X hX').tsum_eq
    have e2 := locExp a X hX'
    rw [e1, e2]
    have : eulerFactorPolynomial a X ≠ 0 := by
      intro h0; rw [h0, inv_zero] at e2; exact Complex.exp_ne_zero _ e2
    exact inv_mul_cancel₀ this
  have hEq := hG.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball (0 : ℂ) r).isPreconnected
    (Metric.mem_ball_self hr) hev
  intro z hz
  by_contra hlt
  push Not at hlt
  have h0 : z ≠ 0 := by rintro rfl; simp at hlt; linarith
  have hmem : z⁻¹ ∈ D := by
    rw [hD, Metric.mem_ball, dist_zero_right, norm_inv]
    rw [inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr h0)]; linarith [mul_comm ‖z‖ r]
  have := hEq hmem
  simp only [eul_inv_zero a z hz h0, mul_zero] at this
  exact zero_ne_one this

end GeneralLinearForms.Proofs₂.EulerProductLogarithm
