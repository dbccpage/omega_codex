import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.LegendreStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.CubicBezout

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG
open MumfordTateTateForms.GP

section
variable {F : Type} [Field F] [CharZero F]
def CoefficientBoundCondition (n : ℕ) (R : F[X]) : Prop := ∃ S : F[X], R = 2 * derivative S * (X ^ 3 - X) - (2 * (n : F[X]) - 1) * S * (3 * X ^ 2 - 1)
def legendreDiscConstant (F : Type) [Field F] (m : ℕ) : F := m.centralBinom / 4 ^ m
theorem centralCoeff_succ (m : ℕ) : 2 * (m + 1) * legendreDiscConstant F (m + 1) = (2 * m + 1) * legendreDiscConstant F m := by
  have := congrArg (Nat.cast : ℕ → F) (Nat.succ_mul_centralBinom_succ m)
  push_cast at this
  unfold legendreDiscConstant; field_simp; linear_combination (2 * 4 ^ m : F) * this

theorem reductionCoeff_succ (m : ℕ) (a b : Fin 2) : (co (m + 1)).2 a b = (4 * (m + 1) : ℚ)⁻¹ * (![(co m).2 0 b + (co m).2 1 b - (co m).1 0 b,
    (co m).2 0 b - (co m).2 1 b - (co m).1 0 b + (co m).1 1 b] a + 6 * m * (co m).2 a b - 2 * (m - 1) * (co m).1 a b) := by
  rw [co]; generalize co m = c
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  congr 3
  fin_cases a <;> simp <;> ring

theorem centralCoeff_reduction_exact (m : ℕ) : ∃ c' : F, 2 * m * legendreDiscConstant F m = (2 * m - 1) * c' ∧ ∀ a : Fin 2,
    CoefficientBoundCondition m (C c' * X ^ a.1 * (X * (X - 1)) ^ m * (X + 1) - (C ((co m).1 a 0 : F) + C ((co m).1 a 1 : F) * X) * (X ^ 3 - X) ^ m) ∧
    CoefficientBoundCondition m (C (legendreDiscConstant F m) * X ^ a.1 * (X * (X - 1)) ^ m - (C ((co m).2 a 0 : F) + C ((co m).2 a 1 : F) * X) * (X ^ 3 - X) ^ m) := by
  induction m with
  | zero => exact ⟨0, by simp, fun a => ⟨⟨0, by simp [co]⟩, 0, by fin_cases a <;> simp [co, legendreDiscConstant]⟩⟩
  | succ m ih =>
    obtain ⟨c', h', h⟩ := ih
    have dq : derivative (X ^ 3 - X : F[X]) = 3 * X ^ 2 - 1 := by simp [map_ofNat]; norm_num
    refine ⟨legendreDiscConstant F m, by push_cast; linear_combination centralCoeff_succ (F := F) m, fun a => ⟨?_, ?_⟩⟩
    · obtain ⟨S, e⟩ := (h a).2
      refine ⟨S * (X ^ 3 - X), ?_⟩
      rw [derivative_mul, dq, show (co (m + 1)).1 = (co m).2 from rfl]; push_cast
      linear_combination (X ^ 3 - X) * e
    · obtain ⟨⟨S₀, e₀⟩, T₀, f₀⟩ := h 0
      obtain ⟨⟨S₁, e₁⟩, T₁, f₁⟩ := h 1
      have k₁ := congrArg C h'
      have k₂ := congrArg C (centralCoeff_succ (F := F) m)
      have k₃ : C ((4 * (m + 1) : F)⁻¹) * (4 * (m + 1)) = (1 : F[X]) := by
        have := congrArg C (inv_mul_cancel₀ (a := (4 * (m + 1) : F)) (mul_ne_zero (by norm_num) (Nat.cast_add_one_ne_zero m)))
        simpa only [map_mul, map_add, map_natCast, map_one, map_ofNat] using this
      have dh : derivative ((X * (X - 1)) ^ (m + 1) : F[X]) = ((m : F[X]) + 1) * (X * (X - 1)) ^ m * (2 * X - 1) := by
        simp only [derivative_pow_succ, derivative_mul, derivative_sub, derivative_X, derivative_one, map_add, map_natCast, map_one]; ring
      have cc : ∀ a b, C (((co (m + 1)).2 a b : ℚ) : F) = C ((4 * (m + 1) : F)⁻¹) * (![C ((co m).2 0 b : F) + C ((co m).2 1 b : F) - C ((co m).1 0 b : F),
          C ((co m).2 0 b : F) - C ((co m).2 1 b : F) - C ((co m).1 0 b : F) + C ((co m).1 1 b : F)] a +
          6 * (m : F[X]) * C ((co m).2 a b : F) - 2 * ((m : F[X]) - 1) * C ((co m).1 a b : F)) := fun a b => by
        rw [reductionCoeff_succ]; push_cast
        simp only [map_mul, map_sub, map_add, map_ofNat, map_natCast, map_one]
        congr 3
        fin_cases a <;> simp
      simp only [map_mul, map_sub, map_add, map_ofNat, map_natCast, map_one, Fin.val_zero, Fin.val_one] at k₁ k₂ e₀ e₁ f₀ f₁
      generalize (4 * (m + 1) : F)⁻¹ = i at k₃ cc
      fin_cases a
      · refine ⟨C i * ((T₀ + T₁ - S₀ + 6 * (m : F[X]) * T₀ - 2 * ((m : F[X]) - 1) * S₀) * (X ^ 3 - X) - C (legendreDiscConstant F m) * (X * (X - 1)) ^ (m + 1)), ?_⟩
        simp only [derivative_mul, derivative_sub, derivative_add, dh, derivative_C, derivative_natCast, derivative_ofNat, derivative_one, cc,
          derivative_X, derivative_X_pow, map_natCast]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, pow_succ _ m]; push_cast
        generalize (X * (X - 1) : F[X]) ^ m = H at *
        generalize (X ^ 3 - X : F[X]) ^ m = Q at *
        linear_combination C i * (X ^ 3 - X) * (f₀ + f₁ - e₀ + 6 * (m : F[X]) * f₀ - 2 * ((m : F[X]) - 1) * e₀) - C (legendreDiscConstant F (m + 1)) * H * X * (X - 1) * k₃ +
          2 * C i * H * X * (X - 1) * k₂ - C i * H * (X ^ 3 - X) * (X + 1) * k₁
      · refine ⟨C i * ((T₀ - T₁ - S₀ + S₁ + 6 * (m : F[X]) * T₁ - 2 * ((m : F[X]) - 1) * S₁) * (X ^ 3 - X) + (C (legendreDiscConstant F m) - C c' * (X + 1)) * (X * (X - 1)) ^ (m + 1)), ?_⟩
        simp only [derivative_mul, derivative_sub, derivative_add, dh, derivative_C, derivative_natCast, derivative_ofNat, derivative_one, cc,
          derivative_X, derivative_X_pow, map_natCast]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, pow_succ _ m]; push_cast
        generalize (X * (X - 1) : F[X]) ^ m = H at *
        generalize (X ^ 3 - X : F[X]) ^ m = Q at *
        linear_combination C i * (X ^ 3 - X) * (f₀ - f₁ - e₀ + e₁ + 6 * (m : F[X]) * f₁ - 2 * ((m : F[X]) - 1) * e₁) - C (legendreDiscConstant F (m + 1)) * H * X ^ 2 * (X - 1) * k₃ +
          2 * C i * H * X ^ 2 * (X - 1) * k₂ - C i * H * (X ^ 3 - X) * (2 * X) * k₁
end

theorem entry_size_le_pow {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (m : ℕ) (a b : Fin 2) : ‖(((co m).2 a b : ℚ) : ℚ_[p])‖ ≤ (m + 2) ^ 2 := by
  have n2 : ‖(2 : ℤ_[p])‖ = 1 := by
    simpa using PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)
  have mon : ∀ (O : Type) [CommRing O] [Nontrivial O], (X ^ 3 - X : O[X]).Monic ∧ (X ^ 3 - X : O[X]).natDegree = 3 ∧
      derivative (X ^ 3 - X : O[X]) = 3 * X ^ 2 - 1 ∧ (IsUnit (2 : O) → IsCoprime (X ^ 3 - X : O[X]) (3 * X ^ 2 - 1)) := fun O _ _ =>
    ⟨by monicity!, by compute_degree!, by simp [map_ofNat]; norm_num, fun h => by
      obtain ⟨u, e⟩ := h.exists_left_inv
      have := congrArg C e
      simp only [map_mul, map_ofNat, map_one] at this
      exact ⟨C u * (-9 * X), C u * (3 * X ^ 2 - 2), by linear_combination this⟩⟩
  obtain ⟨m1, m2, m3, m4⟩ := mon ℤ_[p]
  obtain ⟨q1, q2, q3, q4⟩ := mon ℚ_[p]
  set e := Nat.log p (2 * m + 1)
  obtain ⟨S, R, -, hR, h⟩ := MumfordTateTateForms.KE.red_zero m1 m2 (m3 ▸ m4 (PadicInt.isUnit_iff.2 n2)) m 0 ((p : ℤ_[p]) ^ e) (fun j hj => by
      obtain ⟨v, w, hw, e'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := 2 * j + 1) (by omega) p hp.out.ne_one
      have le : v ≤ e := Nat.le_log_of_pow_le hp.out.one_lt ((Nat.le_of_dvd (by omega) ⟨w, e'⟩).trans (by omega))
      have := congrArg (Nat.cast : ℕ → ℤ_[p]) e'
      push_cast at this
      rw [this, (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 hw))).mul_right_dvd]
      exact pow_dvd_pow _ le)
    (C (m.centralBinom : ℤ_[p]) * X ^ a.1 * (X * (X - 1)) ^ m) (by
      have := a.2
      refine (natDegree_mul_le.trans (add_le_add (natDegree_C_mul_X_pow_le _ _)
        (natDegree_pow_le_of_le (m := 2) m (by compute_degree!)))).trans (by omega))
  obtain ⟨c', -, k⟩ := centralCoeff_reduction_exact (F := ℚ_[p]) m
  obtain ⟨T, k⟩ := (k a).2
  rw [m3, eq_X_add_C_of_natDegree_le_one hR] at h
  have h' := congrArg (Polynomial.map PadicInt.Coe.ringHom) h
  have k4 : C (legendreDiscConstant ℚ_[p] m) * 4 ^ m = m.centralBinom := by
    have := congrArg C (div_mul_cancel₀ (m.centralBinom : ℚ_[p]) (b := 4 ^ m) (pow_ne_zero _ (by norm_num)))
    simpa only [legendreDiscConstant, map_mul, map_pow, map_ofNat, map_natCast] using this
  have hf : C (1 / 2 : ℚ_[p]) * 2 = 1 := by rw [← map_ofNat C 2, ← map_mul]; simp
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_C, map_X, map_pow, map_natCast,
    Polynomial.map_natCast, Polynomial.map_one, Polynomial.map_ofNat, ← derivative_map] at h'
  obtain ⟨u0, u1, -⟩ := MumfordTateTateForms.KE.red_uniq q1 q2 (q3 ▸ q4 two_ne_zero.isUnit) m
    (PadicInt.Coe.ringHom (R.coeff 0) - p ^ e * 4 ^ m * (co m).2 a 0) (PadicInt.Coe.ringHom (R.coeff 1) - p ^ e * 4 ^ m * (co m).2 a 1)
    (2 * (S.map PadicInt.Coe.ringHom - C ((p : ℚ_[p]) ^ e * 4 ^ m) * T)) (by
      simp only [q3, derivative_mul, derivative_sub (f := S.map _), derivative_C, derivative_ofNat]
      simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat]
      linear_combination (p : ℚ_[p][X]) ^ e * 4 ^ m * k - h' - (p : ℚ_[p][X]) ^ e * X ^ a.1 * (X * (X - 1)) ^ m * k4 +
        (S.map PadicInt.Coe.ringHom - (p : ℚ_[p][X]) ^ e * 4 ^ m * T) * (3 * X ^ 2 - 1) * hf)
  have : ‖(p : ℚ_[p]) ^ e * 4 ^ m * (co m).2 a b‖ ≤ 1 := by
    fin_cases b
    exacts [sub_eq_zero.1 u0 ▸ (R.coeff 0).2, sub_eq_zero.1 u1 ▸ (R.coeff 1).2]
  have n4 : ‖(4 : ℚ_[p])‖ = 1 := by
    rw [show (4 : ℚ_[p]) = 2 * 2 by norm_num, norm_mul, show ‖(2 : ℚ_[p])‖ = 1 from n2, one_mul]
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [norm_mul, norm_mul, norm_pow, norm_pow, n4, one_pow, mul_one, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at this
  have l2 : (p : ℝ) ^ e ≤ 2 * m + 1 := by exact_mod_cast Nat.pow_log_le_self p (x := 2 * m + 1) (by omega)
  nlinarith [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end MumfordTateTateForms.LG
