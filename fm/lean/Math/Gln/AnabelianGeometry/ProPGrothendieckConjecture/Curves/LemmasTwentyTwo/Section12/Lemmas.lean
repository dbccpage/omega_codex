import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.V.L
open Polynomial IsUltrametricDist ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {ω : Qb p}
theorem powerCoeff_eq_choose_mul_pow (ω : Qb p) (κ m : ℕ) : PowerCoeff ω κ m = (κ.choose m : ℤ) * ω ^ (κ - m) := by rw [PowerCoeff, add_comm, coeff_X_add_C_pow, mul_comm, Int.cast_natCast]
theorem norm_powerCoeff_le_one (ω1 : ‖ω‖ = 1) (κ m : ℕ) : ‖PowerCoeff ω κ m‖ ≤ 1 := powerCoeff_eq_choose_mul_pow ω κ m ▸ r2_mul (norm_intCast_le_one _ _) (by simp [ω1])
theorem hasSum_powerCoeff_mul_pow (ω : Qb p) (κ : ℕ) (x : ℂ_[p]) : HasSum (fun n => (PowerCoeff ω κ n : ℂ_[p]) * x ^ n) ((ω + x) ^ κ) := by
  rw [add_comm, add_pow, Finset.sum_congr rfl fun n _ => show _ = (PowerCoeff ω κ n : ℂ_[p]) * x ^ n by simp only [powerCoeff_eq_choose_mul_pow, PadicComplex.coe_eq, map_mul, map_pow, Int.cast_natCast, map_natCast]; ring]
  exact hasSum_sum_of_ne_finset_zero fun n o => by simp [powerCoeff_eq_choose_mul_pow, Nat.choose_eq_zero_of_lt (show κ < n by simpa using o)]
end ProPGrothendieck.CurveTowers.V.L
