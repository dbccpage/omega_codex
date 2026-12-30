import Mathlib
import Gln.ForMathlib.NumberTheory.PrimeNumberTheorem.WienerIkehara

namespace Science.PrimeNumberTheorem

theorem psi_div_tendsto_one :
    Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1) := by
  have hr : ∀ n, ArithmeticFunction.vonMangoldt.residueClass (q := 1) 1 n =
      ArithmeticFunction.vonMangoldt n := fun n =>
    Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim (n : ZMod 1) 1) _
  have hp : ∀ x : ℝ, ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k = Chebyshev.psi x :=
    fun x => by rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have := wiener_ikehara (f := fun n => ArithmeticFunction.vonMangoldt n) (A := 1)
    (C := Real.log 4 + 4) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
    (fun n => by
      have := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
      rwa [← hp, Nat.floor_natCast] at this)
    (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (q := 1) 1)
    fun s hs => by
      rw [ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux isUnit_one hs]
      simp [hr]
  simpa only [hp] using this

theorem theta_div_tendsto_one :
    Filter.Tendsto (fun x : ℝ => Chebyshev.theta x / x) Filter.atTop (nhds 1) := by
  have h1 : Real.sqrt =o[Filter.atTop] fun x : ℝ => x := by
    rw [Asymptotics.isLittleO_iff_tendsto (fun x hx => by simp [hx])]
    exact Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr fun x => by simp [Real.sqrt_div_self]
  have h2 := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO h1).tendsto_div_nhds_zero
  have := psi_div_tendsto_one.sub h2
  rw [sub_zero] at this
  exact this.congr fun x => by simp only [Pi.sub_apply]; ring

theorem primeCounting_mul_log_div_tendsto_one :
    Filter.Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)
      Filter.atTop (nhds 1) := by
  have h2 := Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero
  have := theta_div_tendsto_one.add h2
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with x hx
  have : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have : x ≠ 0 := by linarith
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp

end Science.PrimeNumberTheorem
