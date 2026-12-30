import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.Basic

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {K C0 : Subfield CC} {D : CC → CC}

theorem isSubfieldDerivation_pow_succ (hD : isSubfieldDerivation₂ K C0 D) {y : CC} (hy : y ∈ K) (n : ℕ) :
    D (y ^ (n + 1)) = (n + 1 : CC) * y ^ n * D y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hD.2.2.2.1 _ (pow_mem hy _) _ hy, ih]
    push_cast
    ring

theorem coeff_expSeries_eq_pow_mul_inv_factorial (y : CC) (n : ℕ) : PowerSeries.coeff n (es y) = y ^ n * (1 / (n.factorial : CC)) := by
  rw [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]

theorem expSeries_mem_subfieldSeries {y : CC} (hy : y ∈ K) : es y ∈ subfieldCoeffSeries K := by
  intro n
  rw [coeff_expSeries_eq_pow_mul_inv_factorial]
  exact mul_mem (pow_mem hy _) (div_mem (one_mem _) (natCast_mem _ _))

theorem coeffDerivation_expSeries (hD : isSubfieldDerivation₂ K C0 D) {y : CC} (hy : y ∈ K) :
    CoefficientwiseDerivation₂ D (es y) = PowerSeries.C (D y) * PowerSeries.X * es y := by
  have hc : ∀ n : ℕ, (1 / (n.factorial : CC)) ∈ C0 := fun n => div_mem (one_mem _) (natCast_mem _ _)
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk]
  rw [show PowerSeries.C (D y) * PowerSeries.X * es y = PowerSeries.X * (PowerSeries.C (D y) * es y) by ring]
  cases n with
  | zero =>
    rw [coeff_expSeries_eq_pow_mul_inv_factorial, PowerSeries.coeff_zero_X_mul]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact isSubfieldDerivation_map_one hD
  | succ m =>
    rw [coeff_expSeries_eq_pow_mul_inv_factorial, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_mul_inv_factorial, mul_comm,
      isSubfieldDerivation_const_mul hD (hc _) (pow_mem hy _), isSubfieldDerivation_pow_succ hD hy]
    rw [Nat.factorial_succ]
    push_cast
    have h1 : (m.factorial : CC) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have h2 : ((m : CC) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

end
end AbsoluteGrothendieck.TransportRankOne.Der
