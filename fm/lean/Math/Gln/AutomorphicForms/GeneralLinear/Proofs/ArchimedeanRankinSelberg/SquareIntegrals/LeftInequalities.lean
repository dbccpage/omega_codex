import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.LeftCoordinateBounds

open Finset MeasureTheory

namespace GeneralLinearForms.Proofs₂.LeftSquareIntegral

theorem le_mean_of_sq_eq_mul (z X Y : ℝ) (hz : 0 ≤ z) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : z ^ 2 = X * Y) : z ≤ (X + Y) / 2 := by
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (X - Y)]

theorem coord2 (M : ℕ) (u q qb : ℝ) (hu : 0 < u) (h1 : 0 ≤ M + q) (h2 : q ≤ qb) (hqb : qb ≤ 0) :
    (min 1 u) ^ M * u ^ q ≤ 2 ^ (-qb) * (1 + u) ^ qb := by
  have e : (2 : ℝ) ^ (-qb) * (1 + u) ^ qb = ((1 + u) / 2) ^ qb := by
    rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv, mul_comm]
  rw [e]
  rcases le_total u 1 with h | h
  · rw [min_eq_right h, ← Real.rpow_natCast, ← Real.rpow_add hu]
    have a1 : u ^ ((M : ℝ) + q) ≤ 1 := Real.rpow_le_one hu.le h h1
    have a2 : 1 ≤ ((1 + u) / 2) ^ qb := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) hqb
    linarith
  · rw [min_eq_left h, one_pow, one_mul]
    have a1 : u ^ q ≤ u ^ qb := Real.rpow_le_rpow_of_exponent_le h h2
    have a2 : u ^ qb ≤ ((1 + u) / 2) ^ qb := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hqb
    linarith

theorem int1 (μ : Measure ℝ) [μ.IsAddHaarMeasure] (r : ℕ) (qb : ℝ) (hq : qb < -1) :
    Integrable (fun t : Fin r → ℝ => ∏ i, (1 + ‖t i‖) ^ qb) (Measure.pi fun _ => μ) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := μ) (r := -qb) (by simp; linarith)
  simp only [neg_neg] at h
  exact Integrable.fintype_prod (f := fun _ t => (1 + ‖t‖) ^ qb) (μ := fun _ : Fin r => μ) fun _ => h

theorem sq_mul_prod_rpow_eq_mul (r : ℕ) (u α β γ : Fin r → ℝ) (hu : ∀ i, 0 < u i) (hg : ∀ i, 2 * α i = β i + γ i) (w w' l : ℝ) (hl : 0 < l) :
    (w * w' * ∏ i, u i ^ α i) ^ 2 = (w' ^ 2 / l * ∏ i, u i ^ β i) * (w ^ 2 * l * ∏ i, u i ^ γ i) := by
  have e : (∏ i, u i ^ α i) ^ 2 = (∏ i, u i ^ β i) * ∏ i, u i ^ γ i := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_add (hu i), ← hg i, ← Real.rpow_natCast, ← Real.rpow_mul (hu i).le]
    congr 1; push_cast; ring
  rw [mul_pow, mul_pow, e]
  field_simp

theorem sq_mul_prod_rpow_le_prod_one_add_rpow (r A M : ℕ) (u δ γ : Fin r → ℝ) (ρ w l C qb : ℝ) (hu : ∀ i, 0 < u i) (hρ : 1 ≤ ρ) (hρj : ∀ j, (u j)⁻¹ ≤ ρ) (hw0 : 0 ≤ w)
    (hl0 : 0 ≤ l) (hl : l ≤ 2 * ρ) (hw : w * ρ ^ (A + r * M) ≤ C * ∏ i, u i ^ δ i)
    (h1 : ∀ i, 0 ≤ M + (2 * δ i + γ i)) (h2 : ∀ i, 2 * δ i + γ i ≤ qb) (hqb : qb ≤ 0) :
    w ^ 2 * l ^ A * ∏ i, u i ^ γ i ≤ C ^ 2 * 2 ^ A * (2 ^ (-qb)) ^ r * ∏ i, (1 + u i) ^ qb := by
  have hρ0 : 0 < ρ := by linarith
  set P1 := ∏ i, u i ^ δ i with hP1
  set R := ∏ i, u i ^ γ i with hR
  have hR0 : 0 ≤ R := prod_nonneg fun i _ => Real.rpow_nonneg (hu i).le _
  have a1 : w ^ 2 * (ρ ^ (A + r * M)) ^ 2 ≤ C ^ 2 * P1 ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hw 2
    simpa [mul_pow] using this
  have a2 : l ^ A ≤ 2 ^ A * ρ ^ A := by rw [← mul_pow]; exact pow_le_pow_left₀ hl0 hl A
  have a3 : ρ ^ A * ρ ^ (r * M) ≤ (ρ ^ (A + r * M)) ^ 2 := by
    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ hρ (by omega)
  have a4 := LeftMajorant.inv_pow_le_prod_min_one_pow r M u ρ hρ hu hρj
  have eQ : P1 ^ 2 * R = ∏ i, u i ^ (2 * δ i + γ i) := by
    rw [hP1, hR, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [Real.rpow_add (hu i), mul_comm 2 (δ i), Real.rpow_mul (hu i).le]
    norm_num
  have a5 : (∏ j, (min 1 (u j)) ^ M) * ∏ i, u i ^ (2 * δ i + γ i) ≤ (2 ^ (-qb)) ^ r * ∏ i, (1 + u i) ^ qb := by
    rw [← prod_mul_distrib]
    have : ((2 : ℝ) ^ (-qb)) ^ r * ∏ i, (1 + u i) ^ qb = ∏ i : Fin r, (2 ^ (-qb) * (1 + u i) ^ qb) := by
      rw [prod_mul_distrib]; simp
    rw [this]
    exact prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg (le_min zero_le_one (hu i).le) _) (Real.rpow_nonneg (hu i).le _))
      fun i _ => coord2 M (u i) _ qb (hu i) (h1 i) (h2 i) hqb
  set Q := ∏ i, u i ^ (2 * δ i + γ i) with hQ
  have hQ0 : 0 ≤ Q := prod_nonneg fun i _ => Real.rpow_nonneg (hu i).le _
  set Z := ρ ^ (A + r * M) with hZ
  have hZ0 : 0 < Z := by positivity
  have hB : 0 < ρ ^ (r * M) := by positivity
  have b1 : w ^ 2 * l ^ A * R * Z ^ 2 ≤ C ^ 2 * 2 ^ A * Q * ρ ^ A := by
    calc w ^ 2 * l ^ A * R * Z ^ 2 = (w ^ 2 * Z ^ 2) * (l ^ A * R) := by ring
      _ ≤ (C ^ 2 * P1 ^ 2) * (2 ^ A * ρ ^ A * R) := mul_le_mul a1 (mul_le_mul_of_nonneg_right a2 hR0) (by positivity) (by positivity)
      _ = C ^ 2 * 2 ^ A * (P1 ^ 2 * R) * ρ ^ A := by ring
      _ = _ := by rw [eQ]
  have b2 : w ^ 2 * l ^ A * R * (ρ ^ A * ρ ^ (r * M)) ≤ C ^ 2 * 2 ^ A * Q * ρ ^ A :=
    (mul_le_mul_of_nonneg_left a3 (by positivity)).trans b1
  have b3 : w ^ 2 * l ^ A * R * ρ ^ (r * M) ≤ C ^ 2 * 2 ^ A * Q := by
    have hA : 0 < ρ ^ A := by positivity
    refine le_of_mul_le_mul_right ?_ hA
    calc _ = w ^ 2 * l ^ A * R * (ρ ^ A * ρ ^ (r * M)) := by ring
      _ ≤ _ := b2
  have b4 : w ^ 2 * l ^ A * R ≤ C ^ 2 * 2 ^ A * Q * (ρ ^ (r * M))⁻¹ := by
    rw [le_mul_inv_iff₀ hB]; exact b3
  calc _ ≤ C ^ 2 * 2 ^ A * Q * (ρ ^ (r * M))⁻¹ := b4
    _ ≤ C ^ 2 * 2 ^ A * Q * ∏ j, (min 1 (u j)) ^ M := mul_le_mul_of_nonneg_left a4 (by positivity)
    _ = C ^ 2 * 2 ^ A * ((∏ j, (min 1 (u j)) ^ M) * Q) := by ring
    _ ≤ C ^ 2 * 2 ^ A * ((2 ^ (-qb)) ^ r * ∏ i, (1 + u i) ^ qb) := mul_le_mul_of_nonneg_left a5 (by positivity)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.LeftSquareIntegral
