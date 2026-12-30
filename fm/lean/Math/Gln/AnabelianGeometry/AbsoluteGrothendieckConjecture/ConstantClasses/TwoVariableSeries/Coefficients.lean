import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section Formal
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem co_ext {f g : IteratedPowerSeries K} (h : ∀ i j, co f i j = co g i j) : f = g := by
  ext i j; exact h i j

theorem co_mul (f g : IteratedPowerSeries K) (i j : ℕ) : co (f * g) i j =
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ b ∈ Finset.HasAntidiagonal.antidiagonal j, co f a.1 b.1 * co g a.2 b.2 := by
  simp only [co, PowerSeries.coeff_mul, map_sum]

theorem coeff_expSeries_eq_pow_div_factorial (b : K) (i : ℕ) : PowerSeries.coeff i (es b) = b ^ i / (i.factorial : K) := by
  simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem planeExp_eq_map (b c : K) : ex b c = PowerSeries.map (PowerSeries.C (R := K)) (es b) * PowerSeries.C (es c) := by
  ext i : 1
  simp [ex, PowerSeries.coeff_map, coeff_expSeries_eq_pow_div_factorial]

theorem co_ex (b c : K) (i j : ℕ) : co (ex b c) i j = b ^ i / (i.factorial : K) * (c ^ j / (j.factorial : K)) := by
  simp [co, ex, coeff_expSeries_eq_pow_div_factorial]

theorem ex_add (b b' c c' : K) : ex (b + b') (c + c') = ex b c * ex b' c' := by
  simp only [planeExp_eq_map, expSeries_add₅, map_mul]; ring

theorem ex_zero : ex (0 : K) 0 = 1 := by
  simp [planeExp_eq_map, expSeries_zero₅]

theorem twoVarSeries_coeff_restrictYZero (f : IteratedPowerSeries K) (n : ℕ) : PowerSeries.coeff n (restrictYZero f) = co f n 0 := by
  simp [restrictYZero, co, PowerSeries.coeff_map]

theorem restrictYZero_planeExp (b c : K) : restrictYZero (ex b c) = es b := by
  ext n
  rw [twoVarSeries_coeff_restrictYZero, co_ex, coeff_expSeries_eq_pow_div_factorial]; simp

theorem planeEulerOperator_add (f g : IteratedPowerSeries K) : PlaneEulerOperator (f + g) = PlaneEulerOperator f + PlaneEulerOperator g := by
  simp [PlaneEulerOperator, mul_add]

theorem planeEulerOperator_mul (f g : IteratedPowerSeries K) : PlaneEulerOperator (f * g) = PlaneEulerOperator f * g + f * PlaneEulerOperator g := by
  simp only [PlaneEulerOperator, Derivation.leibniz, smul_eq_mul]; ring

theorem eulerDerivation_C (f : PowerSeries K) : PlaneEulerOperator (PowerSeries.C f : IteratedPowerSeries K) = 0 := by
  simp [PlaneEulerOperator]

theorem eulerDerivation_X : PlaneEulerOperator (PowerSeries.X : IteratedPowerSeries K) = PowerSeries.X := by
  simp [PlaneEulerOperator]

theorem planeCoeff_planeEulerOperator (f : IteratedPowerSeries K) (i j : ℕ) : co (PlaneEulerOperator f) i j = (i : K) * co f i j := by
  rcases i with _ | n
  · simp [co, PlaneEulerOperator]
  · simp only [co, PlaneEulerOperator, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    rw [show ((n : PowerSeries K) + 1) = PowerSeries.C ((n : K) + 1) by simp, PowerSeries.coeff_mul_C]
    push_cast; ring

end Formal
end
end AbsoluteGrothendieck.ConstantClassPlane
