import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.LaurentPolynomials

open Filter Complex Polynomial
open scoped Classical Topology
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.RationalSeriesExtension

variable {n : ℕ}

theorem shape (T : PowerSeries ℂ) (Qh : ℂ[X]) (a b : ℕ) (l c : ℂ) (hl : l ≠ 0) (hq : Qh.coeff 0 ≠ 0)
    (h : T * PowerSeries.X ^ a * PowerSeries.C l = PowerSeries.C c * (Qh : PowerSeries ℂ) * PowerSeries.X ^ b) (e : ℕ)
    (he : ∀ ν < e, PowerSeries.coeff ν T = 0) (ν : ℕ) :
    PowerSeries.coeff e T * (Qh.coeff 0 * PowerSeries.coeff (e + ν) T - PowerSeries.coeff e T * Qh.coeff ν) = 0 := by
  by_cases ht : PowerSeries.coeff e T = 0
  · rw [ht, zero_mul]
  have H : ∀ N, (if a ≤ N then PowerSeries.coeff (N - a) T else 0) * l = if b ≤ N then c * Qh.coeff (N - b) else 0 := by
    intro N
    have := congrArg (PowerSeries.coeff N) h
    simpa only [PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C_mul, Polynomial.coeff_coe] using this
  have h1 := H (e + a)
  rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel] at h1
  have hb : b ≤ e + a := by
    by_contra hb; rw [if_neg hb] at h1; exact mul_ne_zero ht hl h1
  rw [if_pos hb] at h1
  have hc : c ≠ 0 := by rintro rfl; rw [zero_mul] at h1; exact mul_ne_zero ht hl h1
  have h2 := H b
  rw [if_pos le_rfl, Nat.sub_self] at h2
  have hab : a ≤ b := by
    by_contra hab; rw [if_neg hab, zero_mul] at h2; exact mul_ne_zero hc hq h2.symm
  rw [if_pos hab] at h2
  have hge : ¬ b - a < e := fun hlt => by rw [he _ hlt, zero_mul] at h2; exact mul_ne_zero hc hq h2.symm
  have hbe : b = e + a := by omega
  subst hbe
  have h3 := H (e + a + ν)
  rw [if_pos (by omega), if_pos (by omega), show e + a + ν - a = e + ν by omega, show e + a + ν - (e + a) = ν by omega] at h3
  rw [Nat.sub_self] at h1
  have : (Qh.coeff 0 * PowerSeries.coeff (e + ν) T - PowerSeries.coeff e T * Qh.coeff ν) * l = 0 := by
    linear_combination Qh.coeff 0 * h3 - Qh.coeff ν * h1
  rw [(mul_eq_zero.1 this).resolve_right hl, mul_zero]

theorem powerSeries_eq_of_identity (A : ℕ → ℂ) (K : ℕ) (P Q : Fin n → ℂ[X]) (lam : ℂ) (β : Fin n → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hs : ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν => A ν * x ^ ν) (c₀ : ℂ) (hI : GammaPolynomialIdentity lam (fun x => (x ^ K)⁻¹ * ∑' ν, A ν * x ^ ν) P Q β c₀) :
    ∃ (a b i : ℕ) (c : ℂ), ((ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk A) * PowerSeries.X ^ a * PowerSeries.C (lam ^ i) =
      PowerSeries.C c * (ScaledPolynomialProduct₂ Q lam β : PowerSeries ℂ) * PowerSeries.X ^ b := by
  obtain ⟨i, i', ρ', hρ', hI⟩ := hI
  refine ⟨dP Q + i', K + dP P + i, i, c₀ * lam ^ i', ?_⟩
  have := coef_of_eq (ScaledPolynomialProduct₂ P lam β * X ^ (dP Q + i') * C (lam ^ i)) (C (c₀ * lam ^ i') * ScaledPolynomialProduct₂ Q lam β * X ^ (K + dP P + i)) A (min ρ ρ') (lt_min hρ hρ')
    (fun x hx => hs x (lt_of_lt_of_le hx (min_le_left _ _))) (fun x hx0 hx => ?_)
  · simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C] at this
    rw [← this]; ring
  · have hI := hI x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
    beta_reduce at hI
    simp only [eval_mul, eval_pow, eval_X, eval_C]
    rw [← prod_eval_mul_pow_eq_eval_Ph P lam β x hx0, ← prod_eval_mul_pow_eq_eval_Ph Q lam β x hx0]
    generalize (∏ j, (P j).eval (β j * (lam / x))) = pp at hI ⊢
    generalize (∏ j, (Q j).eval (β j * (lam / x))) = qq at hI ⊢
    generalize (∑' ν, A ν * x ^ ν) = S at hI ⊢
    have hI' : S * pp * lam ^ i * x ^ i' = c₀ * qq * lam ^ i' * x ^ i * x ^ K := by
      have e1 : S * pp * lam ^ i * x ^ i' = ((x ^ K)⁻¹ * S * pp * (lam / x) ^ i) * (x ^ K * x ^ i * x ^ i') := by rw [div_pow]; field_simp
      rw [e1, hI, div_pow]; field_simp
    simp only [pow_add]
    linear_combination (x ^ dP P * x ^ dP Q) * hI'

theorem identity_of_powerSeries_eq (A : ℕ → ℂ) (K : ℕ) (P Q : Fin n → ℂ[X]) (lam : ℂ) (hl : lam ≠ 0) (β : Fin n → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hs : ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν => A ν * x ^ ν) (c : ℂ) (e : ℕ)
    (h : (ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk A = ((C c * X ^ e * ScaledPolynomialProduct₂ Q lam β : ℂ[X]) : PowerSeries ℂ)) :
    ∃ c₀, GammaPolynomialIdentity lam (fun x => (x ^ K)⁻¹ * ∑' ν, A ν * x ^ ν) P Q β c₀ := by
  refine ⟨c * lam ^ (e + dP Q) / lam ^ (K + dP P), e + dP Q, K + dP P, ρ, hρ, fun x hx0 hx => ?_⟩
  have h1 := eq_of_coef _ _ A h x (hs x hx)
  simp only [eval_mul, eval_pow, eval_X, eval_C] at h1
  rw [← prod_eval_mul_pow_eq_eval_Ph P lam β x hx0, ← prod_eval_mul_pow_eq_eval_Ph Q lam β x hx0] at h1
  generalize (∏ j, (P j).eval (β j * (lam / x))) = pp at h1 ⊢
  generalize (∏ j, (Q j).eval (β j * (lam / x))) = qq at h1 ⊢
  show (x ^ K)⁻¹ * (∑' ν, A ν * x ^ ν) * pp * (lam / x) ^ (e + dP Q) = _
  generalize (∑' ν, A ν * x ^ ν) = S at h1 ⊢
  have e1 : (x ^ K)⁻¹ * S * pp * (lam / x) ^ (e + dP Q) = (pp * x ^ dP P * S) * ((x ^ K)⁻¹ * (x ^ dP P)⁻¹ * (lam / x) ^ (e + dP Q)) := by field_simp
  rw [e1, h1]
  simp only [div_pow, pow_add]
  field_simp

end GeneralLinearForms.Proofs₂.RationalSeriesExtension
