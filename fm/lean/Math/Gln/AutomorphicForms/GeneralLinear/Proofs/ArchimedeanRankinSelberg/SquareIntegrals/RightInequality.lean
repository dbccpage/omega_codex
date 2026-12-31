import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SquareIntegrals.LeftInequalities

open Finset MeasureTheory

namespace GeneralLinearForms.Proofs₂.RightSquareIntegral

theorem sq_mul_prod_rpow_le_prod_mul_inv (r A N K : ℕ) (u δ γ q : Fin r → ℝ) (ρ w l C τ : ℝ) (hu : ∀ i, 0 < u i) (hρ : 1 ≤ ρ) (hρj : ∀ j, 1 + u j ≤ ρ) (hw0 : 0 ≤ w)
    (hl0 : 0 ≤ l) (hl : l ≤ ρ) (hw : w * ρ ^ (A + r * (N + K)) ≤ C * ∏ i, u i ^ δ i)
    (h1 : ∀ i, 2 * δ i + γ i = q i - 1 + τ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ K) :
    w ^ 2 * l ^ A * ∏ i, u i ^ γ i ≤ C ^ 2 * ∏ i, u i ^ (q i - 1) * ((1 + u i) ^ N)⁻¹ := by
  have hρ0 : 0 < ρ := by linarith
  set P1 := ∏ i, u i ^ δ i with hP1
  set R := ∏ i, u i ^ γ i with hR
  have hR0 : 0 ≤ R := prod_nonneg fun i _ => Real.rpow_nonneg (hu i).le _
  set Z := ρ ^ (A + r * (N + K)) with hZ
  have a1 : w ^ 2 * Z ^ 2 ≤ C ^ 2 * P1 ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hw 2
    simpa [mul_pow] using this
  have a2 : l ^ A ≤ ρ ^ A := pow_le_pow_left₀ hl0 hl A
  have a3 : ρ ^ A * ρ ^ (r * (N + K)) ≤ Z ^ 2 := by
    rw [hZ, ← pow_add, ← pow_mul]; exact pow_le_pow_right₀ hρ (by omega)
  set PN := ∏ i, (1 + u i) ^ N with hPN
  set PK := ∏ i, (1 + u i) ^ K with hPK
  have hPN0 : 0 < PN := prod_pos fun i _ => pow_pos (by have := hu i; linarith) _
  have hPK0 : 0 < PK := prod_pos fun i _ => pow_pos (by have := hu i; linarith) _
  have a4 : PN * PK ≤ ρ ^ (r * (N + K)) := by
    rw [hPN, hPK, ← prod_mul_distrib]
    have : ρ ^ (r * (N + K)) = ∏ _j : Fin r, ρ ^ (N + K) := by simp [← pow_mul, mul_comm]
    rw [this]
    refine prod_le_prod₀ (fun i _ => by have := hu i; positivity) fun i _ => ?_
    rw [← pow_add]
    exact pow_le_pow_left₀ (by have := hu i; linarith) (hρj i) _
  set Q0 := ∏ i, u i ^ (q i - 1) with hQ0
  have hQ00 : 0 ≤ Q0 := prod_nonneg fun i _ => Real.rpow_nonneg (hu i).le _
  have eQ : P1 ^ 2 * R ≤ Q0 * PK := by
    rw [hP1, hR, hQ0, hPK, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by have := hu i; positivity) fun i _ => ?_
    have e : (u i ^ δ i) ^ 2 * u i ^ γ i = u i ^ (q i - 1) * u i ^ τ := by
      rw [← Real.rpow_add (hu i), ← h1 i, Real.rpow_add (hu i), mul_comm 2 (δ i), Real.rpow_mul (hu i).le]
      norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hu i).le _)
    calc u i ^ τ ≤ (1 + u i) ^ τ := Real.rpow_le_rpow (hu i).le (by linarith) hτ0
      _ ≤ (1 + u i) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by have := hu i; linarith) hτ
      _ = _ := Real.rpow_natCast _ _
  have b1 : w ^ 2 * l ^ A * R * (PN * PK) ≤ C ^ 2 * Q0 * PK := by
    calc w ^ 2 * l ^ A * R * (PN * PK) ≤ w ^ 2 * ρ ^ A * R * ρ ^ (r * (N + K)) := by gcongr
      _ = w ^ 2 * R * (ρ ^ A * ρ ^ (r * (N + K))) := by ring
      _ ≤ w ^ 2 * R * Z ^ 2 := mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = (w ^ 2 * Z ^ 2) * R := by ring
      _ ≤ (C ^ 2 * P1 ^ 2) * R := mul_le_mul_of_nonneg_right a1 hR0
      _ = C ^ 2 * (P1 ^ 2 * R) := by ring
      _ ≤ C ^ 2 * (Q0 * PK) := mul_le_mul_of_nonneg_left eQ (by positivity)
      _ = _ := by ring
  have b2 : w ^ 2 * l ^ A * R * PN ≤ C ^ 2 * Q0 := by
    refine le_of_mul_le_mul_right ?_ hPK0
    calc _ = w ^ 2 * l ^ A * R * (PN * PK) := by ring
      _ ≤ _ := b1
  have e2 : ∏ i, u i ^ (q i - 1) * ((1 + u i) ^ N)⁻¹ = Q0 * PN⁻¹ := by
    rw [prod_mul_distrib, prod_inv_distrib]
  rw [e2, ← mul_assoc, le_mul_inv_iff₀ hPN0]
  exact b2

end GeneralLinearForms.Proofs₂.RightSquareIntegral
