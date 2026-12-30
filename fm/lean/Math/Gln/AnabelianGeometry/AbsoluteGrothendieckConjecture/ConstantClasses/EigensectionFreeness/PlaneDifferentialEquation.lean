import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.ExponentialRadius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

section Formal
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem coeff_planeEulerOperator (g : IteratedPowerSeries K) (i : ℕ) :
    PowerSeries.coeff i (PlaneEulerOperator g) = (i : PowerSeries K) * PowerSeries.coeff i g := by
  rcases i with _ | i
  · simp [PlaneEulerOperator]
  · rw [PlaneEulerOperator, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

theorem coeff_succ_one_add_planeConst_mul_X_mul (b : K) (g : IteratedPowerSeries K) (i : ℕ) :
    PowerSeries.coeff (i + 1) ((1 + kC b * PowerSeries.X) * g) =
      PowerSeries.coeff (i + 1) g + PowerSeries.C b * PowerSeries.coeff i g := by
  rw [add_mul, one_mul, map_add, mul_assoc, kC, RingHom.comp_apply, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]

theorem coeff_zero_one_add_planeConst_mul_X_mul (b : K) (g : IteratedPowerSeries K) :
    PowerSeries.coeff 0 ((1 + kC b * PowerSeries.X) * g) = PowerSeries.coeff 0 g := by
  rw [add_mul, one_mul, map_add, mul_assoc, kC, RingHom.comp_apply, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]

theorem fr_coeff_Xex (b : K) (c : PowerSeries K) (i : ℕ) :
    PowerSeries.coeff (i + 1) (PowerSeries.X * ex b 0 * PowerSeries.C c) =
      PowerSeries.C (b ^ i / (i.factorial : K)) * c := by
  rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, ex, PowerSeries.coeff_mk, expSeries_zero₅,
    mul_one]

theorem fr_coeff0_Xex (b : K) (c : PowerSeries K) :
    PowerSeries.coeff 0 (PowerSeries.X * ex b 0 * PowerSeries.C c) = 0 := by
  rw [mul_assoc, PowerSeries.coeff_zero_X_mul]

theorem eq_X_mul_ex_mul_C_of_ode (b : K) {g : IteratedPowerSeries K} (h : PlaneEulerOperator g = (1 + kC b * PowerSeries.X) * g) :
    g = PowerSeries.X * ex b 0 * PowerSeries.C (PowerSeries.coeff 1 g) := by
  have e0 : PowerSeries.coeff 0 g = 0 := by
    have := congrArg (PowerSeries.coeff 0) h
    rw [coeff_planeEulerOperator, coeff_zero_one_add_planeConst_mul_X_mul] at this
    simpa using this.symm
  have es' : ∀ i, PowerSeries.coeff (i + 1) g =
      PowerSeries.C (b ^ i / (i.factorial : K)) * PowerSeries.coeff 1 g := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h0 := congrArg (PowerSeries.coeff (i + 1 + 1)) h
      rw [coeff_planeEulerOperator, coeff_succ_one_add_planeConst_mul_X_mul] at h0
      have hu : ((i + 1 + 1 : ℕ) : PowerSeries K) = PowerSeries.C ((i + 1 : ℕ) : K) + 1 := by
        simp
      rw [hu, add_mul, one_mul, add_comm, add_left_cancel_iff, ih, ← mul_assoc, ← map_mul] at h0
      have hne : ((i + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
      have hf : ((i.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      calc PowerSeries.coeff (i + 1 + 1) g = PowerSeries.C (((i + 1 : ℕ) : K)⁻¹) *
            (PowerSeries.C ((i + 1 : ℕ) : K) * PowerSeries.coeff (i + 1 + 1) g) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
        _ = PowerSeries.C (((i + 1 : ℕ) : K)⁻¹ * (b * (b ^ i / (i.factorial : K)))) * PowerSeries.coeff 1 g := by
            rw [h0, ← mul_assoc, ← map_mul]
        _ = _ := by
            congr 2
            rw [Nat.factorial_succ]; push_cast at hne ⊢; field_simp; ring
  ext1 i
  rcases i with _ | i
  · rw [e0, fr_coeff0_Xex]
  · rw [es' i, fr_coeff_Xex]
end Formal

section Rad
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]

theorem norm_mul_lt_expConvergenceRadius_of_converges (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (b : K)
    {c : PowerSeries K} (hc : c ≠ 0) (hT : T2 r ρ (PowerSeries.X * ex b 0 * PowerSeries.C c)) :
    ‖b‖ * r < expConvergenceRadius p := by
  obtain ⟨j, hj⟩ : ∃ j, PowerSeries.coeff j c ≠ 0 := by
    by_contra hh; push Not at hh; exact hc (PowerSeries.ext fun j => by simpa using hh j)
  have hco : ∀ i, co (PowerSeries.X * ex b 0 * PowerSeries.C c) (i + 1) j =
      b ^ i / (i.factorial : K) * PowerSeries.coeff j c := by
    intro i; simp only [co]; rw [fr_coeff_Xex, PowerSeries.coeff_C_mul]
  have hinj : Function.Injective (fun i : ℕ => (i + 1, j)) := fun a b h => by simpa using h
  have h1 := hT.comp hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h1
  apply fr_exp_div hpK hr.le
  have hcj : 0 < ‖PowerSeries.coeff j c‖ := norm_pos_iff.2 hj
  have hρj : 0 < ρ ^ j := pow_pos hρ j
  have h2 := h1.div_const (‖PowerSeries.coeff j c‖ * r * ρ ^ j)
  rw [zero_div] at h2
  refine h2.congr (fun i => ?_)
  simp only [Function.comp, hco, norm_mul]
  field_simp
  ring
end Rad

end
end AbsoluteGrothendieck.ConstantClassPlane.Free
