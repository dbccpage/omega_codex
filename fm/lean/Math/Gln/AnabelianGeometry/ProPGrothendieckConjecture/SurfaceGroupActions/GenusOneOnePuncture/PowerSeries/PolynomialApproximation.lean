import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.SummableOperators
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open PowerSeries
variable {F : Type} [Field F] [CharZero F] {u : F⟦X⟧} (u1 : constantCoeff u = 1)
include u1
theorem X_pow_dvd_sub_of_differential_equation (u2 : (1 + X) * CompatibilityTheory.PowerSeries.derivative F (X * u) = 1) {α : F⟦X⟧} {m n : ℕ} {s : F} (h : X ^ n ∣ (1 + X) * u * (X * CompatibilityTheory.PowerSeries.derivative F (u ^ 2 * α)) - C (m : F) * (u ^ 2 * α))
    (a : m < n → X ^ (m + 1) ∣ α - X ^ m * C s) : X ^ n ∣ u ^ 2 * α - C s * (X * u) ^ m := by
  have d : (1 + X) * u * (X * CompatibilityTheory.PowerSeries.derivative F (C s * (X * u) ^ m)) = C (m : F) * (C s * (X * u) ^ m) := by
    rcases m with _ | m
    · simp
    · rw [← smul_eq_C_mul, Derivation.map_smul, Derivation.leibniz_pow, smul_eq_C_mul, smul_eq_C_mul]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_natCast]
      linear_combination C s * (m + 1 : ℕ) * (X * u) ^ (m + 1) * u2
  replace a : m < n → X ^ (m + 1) ∣ u ^ 2 * α - C s * (X * u) ^ m := fun y => by
    obtain ⟨v, e⟩ : X ∣ u ^ 2 - u ^ m := X_dvd_iff.2 (by simp [u1])
    obtain ⟨w, f⟩ := a y
    exact ⟨u ^ 2 * w + C s * v, by linear_combination u ^ 2 * f + C s * X ^ m * e⟩
  replace h : X ^ n ∣ (1 + X) * u * (X * CompatibilityTheory.PowerSeries.derivative F (u ^ 2 * α - C s * (X * u) ^ m)) - C (m : F) * (u ^ 2 * α - C s * (X * u) ^ m) := by
    convert h using 1
    rw [map_sub]; linear_combination -d
  generalize u ^ 2 * α - C s * (X * u) ^ m = ε at *
  simp only [X_pow_dvd_iff] at *
  intro k
  induction k using Nat.strong_induction_on with | h k i => ?_
  intro x
  obtain rfl | y := eq_or_ne k m
  · exact a x _ (Nat.lt_succ_self _)
  have c : ∀ j, coeff j (X * CompatibilityTheory.PowerSeries.derivative F ε) = j * coeff j ε := fun j => by cases j <;> simp [coeff_succ_X_mul, coeff_derivative, mul_comm]
  have := h k x
  rw [map_sub, A.coeff_mul_of_lower_coeff_eq_zero (fun j w => by rw [c, i j w (by omega), mul_zero]), c, coeff_C_mul] at this
  simpa [u1, ← sub_mul, sub_eq_zero, y] using this
omit [CharZero F]
omit u1 in
theorem constantCoeff_aeval_X_mul (Q : Polynomial F) : constantCoeff (Polynomial.aeval (X * u) Q) = Q.coeff 0 := by
  conv_lhs => rw [← Q.divX_mul_X_add]
  simp
theorem exists_eq_aeval_of_forall_X_pow_dvd_sub {γ : F⟦X⟧} {N : ℕ} (h : ∀ K, ∃ P ∈ Polynomial.degreeLT F N, X ^ K ∣ γ - Polynomial.aeval (X * u) P) : ∃ P : Polynomial F, γ = Polynomial.aeval (X * u) P := by
  have a : ∀ (n : ℕ) (Q : Polynomial F), X ^ n ∣ Polynomial.aeval (X * u) Q → .X ^ n ∣ Q := fun n Q => by
    induction n with
    | zero => simp
    | succ n i =>
      intro y
      obtain ⟨Q, rfl⟩ := i ((pow_dvd_pow _ n.le_succ).trans y)
      rw [map_mul, map_pow, Polynomial.aeval_X, mul_pow, mul_assoc, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff] at y
      exact mul_dvd_mul_left _ (Polynomial.X_dvd_iff.2 (by simpa [u1, constantCoeff_aeval_X_mul] using y))
  obtain ⟨P, b, c⟩ := h N
  refine ⟨P, sub_eq_zero.1 (ext fun k => ?_)⟩
  obtain ⟨Q, d, e⟩ := h (N + (k + 1))
  obtain rfl : Q = P := sub_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_degree_lt (a N _ (by simpa using c.sub ((pow_dvd_pow _ le_self_add).trans e)))
    (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.1 (sub_mem d b)))
  exact X_pow_dvd_iff.1 e k (by omega)
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
