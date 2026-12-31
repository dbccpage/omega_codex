import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.Coefficients

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section Formal
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem doubleCoeff_const_mul (a : K) (f : IteratedPowerSeries K) (i j : ℕ) : co (kC a * f) i j = a * co f i j := by
  simp [co, kC, PowerSeries.coeff_C_mul]

theorem co_X_mul_succ (f : IteratedPowerSeries K) (i j : ℕ) : co (PowerSeries.X * f) (i + 1) j = co f i j := by
  simp [co, PowerSeries.coeff_succ_X_mul]

theorem co_X_mul_zero (f : IteratedPowerSeries K) (j : ℕ) : co (PowerSeries.X * f) 0 j = 0 := by
  simp [co]

theorem eulerDerivation_ex (b c : K) : PlaneEulerOperator (ex b c) = kC b * PowerSeries.X * ex b c := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_planeEulerOperator, mul_assoc, doubleCoeff_const_mul]
  rcases i with _ | n
  · simp [co_X_mul_zero]
  · rw [co_X_mul_succ, co_ex, co_ex, Nat.factorial_succ]
    have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
    ring

theorem restrictYZero_planeEulerOperator (f : IteratedPowerSeries K) : restrictYZero (PlaneEulerOperator f) = PowerSeries.X * PowerSeries.derivative (R := K) (restrictYZero f) := by
  ext n
  rw [twoVarSeries_coeff_restrictYZero, planeCoeff_planeEulerOperator]
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, twoVarSeries_coeff_restrictYZero]
    push_cast; ring

theorem planeCoeff_planeInvolution (f : IteratedPowerSeries K) (i j : ℕ) : co (io2 f) i j = (-1) ^ (i + j) * co f i j := by
  simp only [co, io2, RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  rw [show ((-1 : PowerSeries K) ^ i) = PowerSeries.C ((-1 : K) ^ i) by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_add]
  ring

theorem planeInvolution_planeInvolution (f : IteratedPowerSeries K) : io2 (io2 f) = f := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_planeInvolution, planeCoeff_planeInvolution, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem planeInvolution_planeExp (b c : K) : io2 (ex b c) = ex (-b) (-c) := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_planeInvolution, co_ex, co_ex, neg_pow b, neg_pow c, pow_add]
  ring

theorem planeInvolution_planeEulerOperator (f : IteratedPowerSeries K) : io2 (PlaneEulerOperator f) = PlaneEulerOperator (io2 f) := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_planeInvolution, planeCoeff_planeEulerOperator, planeCoeff_planeEulerOperator, planeCoeff_planeInvolution]
  ring

theorem restrictYZero_planeInvolution (f : IteratedPowerSeries K) : restrictYZero (io2 f) = PowerSeries.rescale (-1 : K) (restrictYZero f) := by
  ext n
  rw [twoVarSeries_coeff_restrictYZero, planeCoeff_planeInvolution, PowerSeries.coeff_rescale, twoVarSeries_coeff_restrictYZero, add_zero]

theorem planeCoeff_coeffMapRescale (σ : K →+* K) (c : K) (f : IteratedPowerSeries K) (i j : ℕ) : co (coeffMapRescale σ c f) i j = c ^ i * σ (co f i j) := by
  simp only [co, coeffMapRescale, RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]

theorem coeffMapRescale_planeExp (σ : K →+* K) (c b b' : K) : coeffMapRescale σ c (ex b b') = ex (c * σ b) (σ b') := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_coeffMapRescale, co_ex, co_ex, map_mul, map_div₀, map_div₀, map_pow, map_pow, map_natCast, map_natCast, mul_pow]
  ring

theorem coeffMapRescale_planeEulerOperator (σ : K →+* K) (c : K) (f : IteratedPowerSeries K) : coeffMapRescale σ c (PlaneEulerOperator f) = PlaneEulerOperator (coeffMapRescale σ c f) := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_coeffMapRescale, planeCoeff_planeEulerOperator, planeCoeff_planeEulerOperator, planeCoeff_coeffMapRescale, map_mul, map_natCast]
  ring

theorem exists_subring_coeffs_mem_subfield (F : Subfield K) : ∃ S : Subring (IteratedPowerSeries K), ∀ f, f ∈ S ↔ InF F f := by
  refine ⟨{ carrier := {f | InF F f}
            mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
    fun f => Iff.rfl⟩
  · intro f g hf hg i j
    rw [co_mul]
    exact sum_mem fun a _ => sum_mem fun b _ => mul_mem (hf _ _) (hg _ _)
  · intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [co, PowerSeries.coeff_one, hi, hj, F.one_mem, F.zero_mem]
  · intro f g hf hg i j
    simpa [co] using add_mem (hf i j) (hg i j)
  · intro i j
    simp [co, F.zero_mem]
  · intro f hf i j
    simpa [co] using neg_mem (hf i j)

theorem planeExp_coeffs_mem_subfield {F : Subfield K} {b c : K} (hb : b ∈ F) (hc : c ∈ F) : InF F (ex b c) := by
  intro i j
  rw [co_ex]
  exact mul_mem (div_mem (pow_mem hb i) (natCast_mem F _)) (div_mem (pow_mem hc j) (natCast_mem F _))

end Formal
end
end AbsoluteGrothendieck.ConstantClassPlane
