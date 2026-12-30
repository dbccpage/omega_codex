import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.PolynomialGauge
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.SeriesBoundedBelow

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (j : PowerSeries k →ₐ[k] Ω) {κ : k} (κ0 : κ ≠ 0)
theorem algHom_coe_polynomial_eq_aeval (p : Polynomial k) : j (p : PowerSeries k) = Polynomial.aeval (j PowerSeries.X) p := by
  have hC (a : k) : j (PowerSeries.C a) = algebraMap k Ω a := j.commutes a
  induction p using Polynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp [hC]
theorem coeff_mp_mgX (q : Polynomial (Polynomial k)) (m : ℕ) : PowerSeries.coeff m (mp j.toRingHom (mgX q)) = Polynomial.C (Polynomial.aeval (j PowerSeries.X) (q.coeff m)) := by
  simp [mp, mgX, ← algHom_coe_polynomial_eq_aeval]
theorem mp_mgX_monomial (i' j' : ℕ) (a : k) : mp j.toRingHom (mgX (Polynomial.monomial j' (Polynomial.monomial i' a))) = PowerSeries.C (Polynomial.C (a • j PowerSeries.X ^ i')) * PowerSeries.X ^ j' := PowerSeries.ext fun m => by
  rw [coeff_mp_mgX, PowerSeries.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
  split_ifs with a b b
  · rw [Polynomial.aeval_monomial, Algebra.smul_def]
  · exact absurd a.symm b
  · exact absurd b.symm a
  · simp
include κ0
theorem placedSeries_zero (ξ : k) : placedSeries κ (0 : PolynomialPowerSeries Ω) ξ = 0 := by
  rcases placedSeries_eq_coeff_or_eq_zero (Ω := Ω) κ0 ξ with ⟨j, -, h⟩ | ⟨-, h⟩ <;> simp [h]
theorem placedSeries_homogeneous_mul {q : Polynomial (Polynomial k)} {δ : k} (hq : ∀ i' j' : ℕ, (q.coeff j').coeff i' ≠ 0 → (i' + 2 * j') * κ = δ) (f : PolynomialPowerSeries Ω) (θ ξ : k) :
    placedSeries κ (mp j.toRingHom (mgX q) * f) (ξ - θ) = Polynomial.aeval (scaledShift κ (j PowerSeries.X)) (q.eval 1) (fun ξ' => placedSeries κ f (ξ' - (θ + δ))) ξ := by
  let Pr : Polynomial (Polynomial k) → Prop := fun q => placedSeries κ (mp j.toRingHom (mgX q) * f) (ξ - θ) = Polynomial.aeval (scaledShift κ (j PowerSeries.X)) (q.eval 1) (fun ξ' => placedSeries κ f (ξ' - (θ + δ))) ξ
  have p0 : Pr 0 := by simp [Pr, placedSeries_zero κ0]
  have pa (a b) (ha : Pr a) (hb : Pr b) : Pr (a + b) := by
    simp only [Pr] at ha hb ⊢
    rw [map_add, map_add, add_mul, placedSeries_add κ0, ha, hb, Polynomial.eval_add, map_add]
    rfl
  have pm (i' j' : ℕ) (a : k) (h : a ≠ 0 → (i' + 2 * j') * κ = δ) : Pr (Polynomial.monomial j' (Polynomial.monomial i' a)) := by
    by_cases a0 : a = 0
    · rw [a0, map_zero, map_zero]
      exact p0
    · simp only [Pr]
      rw [mp_mgX_monomial, mul_assoc, placedSeries_C_mul κ0, placedSeries_X_pow_mul κ0, Polynomial.eval_monomial, one_pow, mul_one, aeval_scaledShift_monomial, ← Polynomial.smul_eq_C_mul, smul_assoc]
      congr 3
      linear_combination -(h a0)
  have dec : q = ∑ j' ∈ q.support, ∑ i' ∈ (q.coeff j').support, Polynomial.monomial j' (Polynomial.monomial i' ((q.coeff j').coeff i')) := by
    conv_lhs => rw [q.as_sum_support]
    exact Finset.sum_congr rfl fun j' _ => by
      conv_lhs => rw [(q.coeff j').as_sum_support, map_sum]
  show Pr q
  rw [dec]
  exact Finset.sum_induction _ Pr pa p0 fun j' _ => Finset.sum_induction _ Pr pa p0 fun i' _ => pm i' j' _ (hq i' j')
end ProPGrothendieck.SO.A.U
