import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GaussSums.AtMostOneShell

open Filter Complex MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussSumSingleShell₂

variable {K : Type} [NormedField K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
variable {μ : Measure K} {ψ : K → ℂ} {ρ : ℝ} {ξ : Kˣ →* ℂˣ} {ϖ : Kˣ} {t : K}

theorem lc_cont (g : K → ℂ) {r : ℝ} (hr : 0 < r) (h : ∀ x z, ‖z‖ ≤ r → g (x + z) = g x) : Continuous g := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq g).2 fun x => ?_)
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have := h x (y - x) hy
  simpa using this

def fU (ξ : Kˣ →* ℂˣ) (x : K) : ℂ := if ‖x‖ = 1 then X ξ x else 0
def hB (β : ℝ) (y : K) : ℂ := if ‖y‖ ≤ β then 1 else 0

theorem unitFunction_add_of_norm_le (D : Dat μ ψ ρ ξ ϖ t) (x z : K) (hz : ‖z‖ ≤ ‖t‖) : fU ξ (x + z) = fU ξ x := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz D.t1
  unfold fU
  by_cases hx : ‖x‖ = 1
  · have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
    have hzx : ‖z / x‖ ≤ ‖t‖ := by rw [norm_div, hx, div_one]; exact hz
    have hn : ‖1 + z / x‖ = 1 := by rw [norm_add_eq_of_norm_lt (by rw [norm_one]; exact lt_of_le_of_lt hzx D.t1), norm_one]
    have hu0 : 1 + z / x ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
    have := X_mul ξ (Units.mk0 _ hu0) x
    rw [D.xt (Units.mk0 _ hu0) (by simpa using hzx)] at this
    simp only [Units.val_mk0, Units.val_one, one_mul] at this
    rw [if_pos hx, if_pos (by rw [norm_add_eq_of_norm_lt (by rw [hx]; exact hz1), hx]), ← this]; congr 1; field_simp
  · rw [if_neg hx, if_neg]
    intro h
    have := norm_add_eq_of_norm_lt (x := x + z) (z := -z) (by rw [norm_neg, h]; exact hz1)
    rw [add_neg_cancel_right] at this; exact hx (this.trans h)

theorem hB_add_of_norm_le {β : ℝ} (y z : K) (hz : ‖z‖ ≤ β) : hB β (y + z) = hB β y := by
  unfold hB
  by_cases hy : ‖y‖ ≤ β
  · rw [if_pos hy, if_pos ((IsUltrametricDist.norm_add_le_max y z).trans (max_le hy hz))]
  · rw [if_neg hy, if_neg]
    intro h
    have := IsUltrametricDist.norm_add_le_max (y + z) (-z)
    rw [add_neg_cancel_right, norm_neg] at this
    exact hy (this.trans (max_le h hz))

theorem psi_inv (D : Dat μ ψ ρ ξ ϖ t) (x z : K) (hz : ‖z‖ ≤ ρ) : ψ (x + z) = ψ x := by rw [D.add, D.one z hz, mul_one]

theorem ball_ne [ProperSpace K] [μ.IsAddHaarMeasure] (a : K) {r : ℝ} (hr : 0 < r) : ∫ x, (if ‖x - a‖ ≤ r then (1 : ℂ) else 0) ∂μ ≠ 0 := by
  have : (fun x : K => if ‖x - a‖ ≤ r then (1 : ℂ) else 0) = (Metric.closedBall a r).indicator fun _ => (1 : ℂ) := by
    funext x; simp [indicator, Metric.mem_closedBall, dist_eq_norm]
  rw [this, integral_indicator_const _ measurableSet_closedBall]
  have h1 := (Metric.measure_closedBall_pos μ a hr).ne'
  have h2 := (measure_closedBall_lt_top (μ := μ) (x := a) (r := r)).ne
  simp [Measure.real, ENNReal.toReal_eq_zero_iff, h1, h2]

theorem F0 (D : Dat μ ψ ρ ξ ϖ t) (hI : ∀ e : ℤ, ∫ x, gI ψ ξ ϖ e x ∂μ = 0) (y : K) : ∫ x, fU ξ x * ψ (x * y) ∂μ = 0 := by
  by_cases hy : y = 0
  · obtain ⟨u, hu, hu1⟩ := exists_unit_character_ne_one D
    have h := int_mul D.sc u.val u.ne_zero (fun x => fU ξ x * ψ (x * y))
    have h2 : (fun x => fU ξ (u.val * x) * ψ (u.val * x * y)) = fun x => (ξ u : ℂ) * (fU ξ x * ψ (x * y)) := by
      funext x; unfold fU; rw [norm_mul, hu, one_mul, hy, mul_zero, mul_zero, X_mul]
      split_ifs <;> ring
    rw [h2, integral_const_mul, hu, inv_one, one_smul] at h
    have h3 : ((ξ u : ℂ) - 1) * ∫ x, fU ξ x * ψ (x * y) ∂μ = 0 := by linear_combination h
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => hu1 (Units.ext (by simpa using sub_eq_zero.1 h4))
  · obtain ⟨e, he⟩ := D.val y hy
    have h := int_mul D.sc y⁻¹ (inv_ne_zero hy) (fun x => fU ξ x * ψ (x * y))
    have h2 : (fun x => fU ξ (y⁻¹ * x) * ψ (y⁻¹ * x * y)) = fun x => (ξ (Units.mk0 y hy)⁻¹ : ℂ) * gI ψ ξ ϖ e x := by
      funext x
      have h3 := X_mul ξ (Units.mk0 y hy)⁻¹ x
      rw [Units.val_inv_eq_inv_val, Units.val_mk0] at h3
      have h4 : ‖y⁻¹ * x‖ = 1 ↔ ‖x‖ = ‖ϖ.val‖ ^ e := by
        rw [norm_mul, norm_inv, ← he, inv_mul_eq_one₀ (norm_ne_zero_iff.2 hy)]; exact eq_comm
      unfold fU gI
      rw [h3, show y⁻¹ * x * y = x by field_simp]
      by_cases hx : ‖x‖ = ‖ϖ.val‖ ^ e
      · rw [if_pos hx, if_pos (h4.2 hx)]; ring
      · rw [if_neg hx, if_neg (fun h => hx (h4.1 h))]; ring
    rw [h2, integral_const_mul, hI e, mul_zero] at h
    have h5 : ‖y⁻¹‖⁻¹ ≠ 0 := by simpa using hy
    exact (smul_eq_zero.1 h.symm).resolve_left h5

end GeneralLinearForms.Proofs₂.GaussSumSingleShell₂
