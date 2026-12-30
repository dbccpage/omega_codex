import Mathlib

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open PowerSeries
variable {F : Type} [Field F] [CharZero F]
theorem proportional_of_wronskian_eq_zero {A B : F⟦X⟧} (a : A ≠ 0) (b : B ≠ 0) (h : PowerSeries.derivative (R := F) A * B = A * PowerSeries.derivative (R := F) B) : ∃ r ≠ 0, B = C r * A := by
  have k {A B : F⟦X⟧} (b : B ≠ 0) (h : PowerSeries.derivative (R := F) A * B = A * PowerSeries.derivative (R := F) B) (d : A ∣ B) : ∃ r ≠ 0, B = C r * A := by
    obtain ⟨q, rfl⟩ := d
    have : q = C (constantCoeff q) := derivative.ext (mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul b)) (by
      simp only [Derivation.leibniz, smul_eq_mul, derivative_C] at h ⊢; linear_combination -h)) (by simp)
    exact ⟨constantCoeff q, fun z => b (by rw [this, z]; simp), by rw [← this, mul_comm]⟩
  refine (ValuationRing.dvd_total A B).elim (k b h) fun d => ?_
  obtain ⟨r, c, e⟩ := k a (by linear_combination -h) d
  exact ⟨r⁻¹, inv_ne_zero c, by rw [e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ c, map_one, one_mul]⟩
variable {t : F⟦X⟧} (t0 : constantCoeff t = 0) (t1 : (1 + X) * PowerSeries.derivative (R := F) t = 1)
def eulerOperatorAdd (t : F⟦X⟧) (j : F) (N : F⟦X⟧) : F⟦X⟧ := t * (1 + X) * PowerSeries.derivative (R := F) N + C j * N
include t0 t1
omit [CharZero F] in
theorem exists_unit_eq_X_mul : ∃ u : F⟦X⟧ˣ, t = X * u.1 ∧ constantCoeff u.1 = 1 := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.2 t0
  have : constantCoeff u = 1 := by simpa using congrArg constantCoeff t1
  obtain ⟨v, rfl⟩ : IsUnit u := isUnit_iff_constantCoeff.2 (this ▸ isUnit_one)
  exact ⟨v, rfl, this⟩
theorem exists_eq_aeval_of_euler_operator_equation (s : Finset ℕ) (g : ℕ → F) (n : ∃ i ∈ s, g i ≠ 0) (j : F) (N : F⟦X⟧) (h : ∑ i ∈ s, C (g i) * (eulerOperatorAdd t j)^[i] N = 0) : ∃ Q : Polynomial F, N = Polynomial.aeval t Q := by
  obtain ⟨u, e, -⟩ := exists_unit_eq_X_mul t0 t1
  have st (j N) (h : ∑ i ∈ s, C (g i) * (eulerOperatorAdd t j)^[i] N = 0) : ∃ c R, N = C c + t * R ∧ (∑ i ∈ s, g i * j ^ i) * c = 0 ∧ ∑ i ∈ s, C (g i) * (eulerOperatorAdd t (j + 1))^[i] R = 0 := by
    obtain ⟨R, r⟩ : t ∣ N - C (constantCoeff N) := by rw [e, Units.mul_right_dvd, X_dvd_iff]; simp
    generalize constantCoeff N = c at r
    obtain rfl := eq_add_of_sub_eq' r
    have k (i) : (eulerOperatorAdd t j)^[i] (C c + t * R) = C (j ^ i * c) + t * (eulerOperatorAdd t (j + 1))^[i] R := by
      induction i with
      | zero => simp
      | succ i ih =>
        simp only [Function.iterate_succ_apply', ih, eulerOperatorAdd, map_add, Derivation.leibniz, derivative_C, smul_eq_mul]
        simp only [map_mul, pow_succ, map_one]
        linear_combination t * (eulerOperatorAdd t (j + 1))^[i] R * t1
    simp only [k, mul_add, Finset.sum_add_distrib, mul_left_comm _ t, ← Finset.mul_sum, ← map_mul, ← map_sum, ← mul_assoc (g _), ← Finset.sum_mul] at h
    have z := congrArg constantCoeff h
    rw [map_add, map_mul _ t, t0, zero_mul, add_zero, constantCoeff_C, map_zero] at z
    rw [z, map_zero, zero_add] at h
    exact ⟨c, R, rfl, z, (mul_eq_zero.1 h).resolve_left (e ▸ mul_ne_zero X_ne_zero u.ne_zero)⟩
  obtain ⟨K, hK⟩ : BddAbove {k : ℕ | ∑ i ∈ s, g i * (j + k) ^ i = 0} := by
    obtain ⟨i, m, n⟩ := n
    have := (Polynomial.finite_setOfPred_isRoot (p := ∑ i ∈ s, Polynomial.monomial i (g i)) fun z => n (by
      simpa [Polynomial.coeff_monomial, m] using congrArg (Polynomial.coeff · i) z)).preimage (f := fun k : ℕ => j + k) fun _ _ _ _ e => Nat.cast_injective (add_left_cancel e)
    simpa [Polynomial.eval_finsetSum] using this.bddAbove
  have a (m : ℕ) : ∀ k > K, ∀ N, ∑ i ∈ s, C (g i) * (eulerOperatorAdd t (j + k))^[i] N = 0 → X ^ m ∣ N := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro k l N h
      obtain ⟨c, R, rfl, x, y⟩ := st _ N h
      rw [(mul_eq_zero.1 x).resolve_left fun z => l.not_ge (hK z), map_zero, zero_add, pow_succ']
      exact mul_dvd_mul (X_dvd_iff.2 t0) (ih (k + 1) (by omega) R (by simpa [add_assoc] using y))
  have b (k : ℕ) : ∃ (Q : Polynomial F) (R : _), N = Polynomial.aeval t Q + t ^ k * R ∧ ∑ i ∈ s, C (g i) * (eulerOperatorAdd t (j + k))^[i] R = 0 := by
    induction k with
    | zero => exact ⟨0, N, by simp, by simpa using h⟩
    | succ k ih =>
      obtain ⟨Q, R, rfl, y⟩ := ih
      obtain ⟨c, R, rfl, -, y⟩ := st _ R y
      exact ⟨Q + .X ^ k * .C c, R, by simp; ring, by simpa [add_assoc] using y⟩
  obtain ⟨Q, R, rfl, y⟩ := b (K + 1)
  exact ⟨Q, by rw [show R = 0 from ext fun m => X_pow_dvd_iff.1 (a (m + 1) _ (by omega) R y) m (by omega)]; simp⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
