import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.ExponentialRadius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem coeff_expSeries_eq_pow_div_factorial₂ (b : K) (i : ℕ) : PowerSeries.coeff i (es b) = b ^ i / (i.factorial : K) := by
  simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem derivative_expSeries₂ (b : K) : PowerSeries.derivative (R := K) (es b) = PowerSeries.C b * es b := by
  ext i
  have hf : ((i.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hne : (i : K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂, coeff_expSeries_eq_pow_div_factorial₂, Nat.factorial_succ]
  push_cast; field_simp; ring

theorem expSeries_ne_zero (b : K) : es b ≠ 0 := (expSeriesUnit b).ne_zero

theorem solution_of_derivative_equation (b : K) {g : PowerSeries K} (h : PowerSeries.derivative (R := K) g = PowerSeries.C b * g) :
    g = PowerSeries.C (PowerSeries.coeff 0 g) * es b := by
  ext i
  rw [PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂]
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 := congrArg (PowerSeries.coeff i) h
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, ih] at h0
    have hf : ((i.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hne : (i : K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
    rw [eq_div_of_mul_eq hne h0, Nat.factorial_succ]
    push_cast; field_simp; ring

variable [IsUltrametricDist K] {r : ℝ}

theorem fr_TT_iff (hr : 0 < r) (f : PowerSeries K) : f ∈ TT K r ↔ Conv r f := by
  rw [mem_TT, abs_of_pos hr]

theorem fr_C_TT (hr : 0 < r) (a : K) : PowerSeries.C a ∈ TT K r := by
  rw [fr_TT_iff hr, ← (T2_C (K := K) hr hr _).1]
  exact (twoVarTate_planeConst_and_gaussNorm hr hr a).1

theorem fr_X_TT (hr : 0 < r) : (PowerSeries.X : PowerSeries K) ∈ TT K r := by
  rw [fr_TT_iff hr]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [PowerSeries.coeff_X, if_neg (by omega)]; simp

theorem fr_conv_der (hr : 0 < r) {g : PowerSeries K} (hg : Conv r g) : Conv r (PowerSeries.derivative (R := K) g) := by
  have h1 := ((tendsto_add_atTop_iff_nat 1).2 hg).div_const r
  rw [zero_div] at h1
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) h1
  rw [PowerSeries.coeff_derivative, norm_mul, pow_succ, ← mul_assoc, mul_div_assoc, div_self hr.ne', mul_one]
  have : ‖(i : K) + 1‖ ≤ 1 := by exact_mod_cast IsUltrametricDist.norm_natCast_le_one K (i + 1)
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) this

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem fr_rep_der (hr : 0 < r) {β : (Fin h → ℤ_[p]) → K} {f : PowerSeries K} {T g} (hg : Rep β r f T g) (b : K) :
    Rep β r (PowerSeries.derivative (R := K) f - PowerSeries.C b * f) T
      (fun a => PowerSeries.derivative (R := K) (g a) - PowerSeries.C (b - β a) * g a) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [hg.1, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Derivation.leibniz, derivative_expSeries₂, map_sub, smul_eq_mul]; ring
  · rw [← fr_TT_iff hr]
    exact sub_mem ((fr_TT_iff hr _).2 (fr_conv_der hr (hg.2 a ha)))
      (mul_mem (fr_C_TT hr _) ((fr_TT_iff hr _).2 (hg.2 a ha)))
end

variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h)

theorem fr_hol_zero {n : ℕ} (b : D.K) (hb : ∀ a, expConvergenceRadius p ≤ ‖b - D.β a‖ * D.r n) {f : PowerSeries D.K}
    (hf : IsHolomorphicOverRadius D.β (D.r n) f) (hE : PowerSeries.derivative (R := D.K) f = PowerSeries.C b * f) : f = 0 := by
  have hr := D.r_pos n
  obtain ⟨c, -, -, hc, hc'⟩ := D.r_val n
  obtain ⟨Ξ, -, -, h1, h2, -⟩ := (D.hInd D.K D.io h D.β D.io_norm D.β_lin).2 (D.r n) hr ⟨c, hc⟩ hc'
  obtain ⟨g, hg⟩ := h1 f hf
  have h3 := fr_rep_der hr hg b
  rw [hE, sub_self] at h3
  rw [hg.1]
  refine Finset.sum_eq_zero fun a ha => ?_
  have h4 := solution_of_derivative_equation _ (sub_eq_zero.1 (h2 _ h3 a ha))
  by_cases h0 : PowerSeries.coeff 0 (g a) = 0
  · rw [h4, h0]; simp
  · exfalso
    have h5 : es (b - D.β a) ∈ TT D.K (D.r n) := by
      have := mul_mem (fr_C_TT hr (PowerSeries.coeff 0 (g a))⁻¹) ((fr_TT_iff hr _).2 (hg.2 a ha))
      rwa [h4, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul] at this
    rw [fr_TT_iff hr] at h5
    simp only [Conv, coeff_expSeries_eq_pow_div_factorial₂] at h5
    exact absurd (fr_exp_div D.norm_p hr.le h5) (not_lt.2 (hb a))

end
end AbsoluteGrothendieck.ConstantClassPlane.Free
