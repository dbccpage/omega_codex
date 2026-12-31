import Gln.AnabelianGeometry.TeichmullerForms.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
open Filter Topology Metric PowerSeries
open scoped Nat

def discFunctions : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f (ball 0 1)}
  mul_mem' := AnalyticOnNhd.mul
  add_mem' := AnalyticOnNhd.add
  algebraMap_mem' _ := analyticOnNhd_const

theorem analyticOnNhd (f : discFunctions) : AnalyticOnNhd ℂ f.1 (ball 0 1) := f.2

def discDeriv (f : discFunctions) : discFunctions := ⟨deriv f.1, (analyticOnNhd f).deriv⟩

def taylorSeries : discFunctions →ₐ[ℂ] ℂ⟦X⟧ :=
  have h (f : discFunctions) (n : ℕ) : ContDiffAt ℂ n f.1 0 := (f.2 0 (by simp)).contDiffAt
  .ofLinearMap
    { toFun f := .mk fun n => iteratedDeriv n f.1 0 / n.factorial
      map_add' f g := by ext n; simp [iteratedDeriv_add (h f n) (h g n), add_div]
      map_smul' c f := by ext n; simp [mul_div_assoc] }
    (by ext (_ | n) <;> simp [Pi.one_def, iteratedDeriv_const]) fun f g => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, MulMemClass.coe_mul, coeff_mk, coeff_mul,
        iteratedDeriv_mul (h f n) (h g n), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Nat.cast_ne_zero (R := ℂ).2 n.factorial_ne_zero
      rw [Nat.cast_choose ℂ (Finset.mem_range_succ_iff.1 hi)]
      field_simp

theorem coeff_taylorSeries (f : discFunctions) (n : ℕ) :
    (taylorSeries f).coeff n = iteratedDeriv n f.1 0 / n ! :=
  coeff_mk n fun n => iteratedDeriv n f.1 0 / n.factorial

theorem hasSum_taylorSeries (f : discFunctions) {z : ℂ} (hz : z ∈ ball 0 1) :
    HasSum (fun n => (taylorSeries f).coeff n * z ^ n) (f.1 z) := by
  refine (Complex.hasSum_taylorSeries_on_ball (analyticOnNhd f).differentiableOn hz).congr_fun fun n => ?_
  simp [coeff_taylorSeries]; ring

theorem taylorSeries_eq_iff {f g : discFunctions} :
    taylorSeries f = taylorSeries g ↔ Set.EqOn f.1 g.1 (ball 0 1) := by
  refine ⟨fun h z hz => (hasSum_taylorSeries f hz).unique (h ▸ hasSum_taylorSeries g hz), fun h => ?_⟩
  ext n
  simp only [coeff_taylorSeries, (h.eventuallyEq_of_mem (ball_mem_nhds _ one_pos)).iteratedDeriv_eq]

theorem derivative_taylorSeries (f : discFunctions) :
    derivative (taylorSeries f) = taylorSeries (discDeriv f) := by
  ext n
  have := Nat.cast_add_one_ne_zero (R := ℂ) n
  simp only [coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ', discDeriv, Nat.factorial_succ]
  push_cast; field_simp

variable {a : ℂ⟦X⟧}

theorem summable_of_mem_range (ha : a ∈ taylorSeries.range) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Summable fun n => ‖a.coeff n‖ * r ^ n := by
  obtain ⟨f, rfl⟩ := ha
  simpa [abs_of_pos hr.1] using (hasSum_taylorSeries f (z := r) (by simp [abs_of_pos hr.1, hr.2])).summable.norm

theorem mem_range_of_bounded (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ c, ∀ n, ‖a.coeff n‖ * r ^ n ≤ c) :
    a ∈ taylorSeries.range := by
  let p := FormalMultilinearSeries.ofScalars ℂ (a.coeff ·)
  have hp : 1 ≤ p.radius := ENNReal.le_of_forall_pos_nnreal_lt fun r h0 h1 => by
    obtain ⟨c, hc⟩ := h r ⟨h0, by exact_mod_cast h1⟩
    exact p.le_radius_of_bound c (by simpa [p] using hc)
  have hs := (p.hasFPowerSeriesOnBall (one_pos.trans_le hp)).mono one_pos hp
  refine ⟨⟨p.sum, fun z hz => hs.analyticAt_of_mem ?_⟩, ext fun n => (coeff_taylorSeries _ _).trans ?_⟩
  · rwa [← ENNReal.coe_one, eball_coe]
  · simpa [p] using congrArg (·.coeff n)
      (hs.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hs.hasFPowerSeriesAt)

theorem convergesOnDisc_iff : ConvergesOnDisc a ↔ a ∈ taylorSeries.range :=
  ⟨fun h => mem_range_of_bounded fun r hr => (h r hr).bddAbove_range.imp fun _ hc n => hc ⟨n, rfl⟩,
    fun h _ hr => (summable_of_mem_range h hr).tendsto_atTop_zero⟩

theorem mem_range_of_derivative_eq {J : Type} [Fintype J] {y : J → ℂ⟦X⟧} {B : J → J → ℂ⟦X⟧}
    (hB : ∀ j k, B j k ∈ taylorSeries.range) (h : ∀ j, derivative (y j) = ∑ k, B j k * y k) (j : J) :
    y j ∈ taylorSeries.range := by
  refine mem_range_of_bounded fun r hr => ?_
  have h0 := hr.1
  obtain ⟨N, hN⟩ := Finite.exists_le fun j => ⌈∑ k, ∑' n, ‖(B j k).coeff n‖ * r ^ n⌉₊
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : J × Fin (N + 1) => ‖(y p.1).coeff p.2‖ * r ^ p.2.1
  have hc0 : 0 ≤ c := le_trans (by positivity) (hc (j, 0))
  refine ⟨c, fun n => ?_⟩
  induction n using Nat.strong_induction_on generalizing j with | _ n ih =>
  by_cases hn : n < N + 1
  · exact hc (j, ⟨n, hn⟩)
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e (k) : ‖(B j k * y k).coeff n‖ * r ^ n ≤ (∑' n, ‖(B j k).coeff n‖ * r ^ n) * c := by
    grw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, norm_sum_le,
      ← (summable_of_mem_range (hB j k) hr).sum_le_tsum (.range (n + 1)) fun _ _ => by positivity]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, ← pow_mul_pow_sub r (Finset.mem_range_succ_iff.1 hi), mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (ih _ (by omega) k) (by positivity)
  have : ‖(derivative (y j)).coeff n‖ * r ^ n ≤ (n + 1 : ℕ) * c := by
    grw [h, map_sum, norm_sum_le, Finset.sum_mul, Finset.sum_le_sum fun k _ => e k, ← Finset.sum_mul,
      Nat.ceil_le.1 ((hN j).trans (show N ≤ n + 1 by omega))]
  rw [coeff_derivative, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast, mul_right_comm, mul_comm] at this
  grw [pow_le_pow_of_le_one h0.le hr.2.le n.le_succ]
  exact le_of_mul_le_mul_left this (by positivity)

theorem derivative_coe (a : ℂ⟦X⟧) :
    LaurentSeries.derivative ℂ (a : LaurentSeries ℂ) = (derivative a : ℂ⟦X⟧) := by
  ext n
  rcases n with n | _ | n
  · have := LaurentSeries.coeff_coe_powerSeries a (n + 1)
    push_cast at this
    simp [this, coeff_derivative, mul_comm]
  · simp [coeff_coe]
  · simp [coeff_coe]; omega

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
