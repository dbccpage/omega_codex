import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate

lemma final_arith {T H b Kω Cω Kg δ θ C₁ A : ℝ} {R N n : ℕ} (hT : 1 ≤ T) (hC : 1 ≤ C₁) (hH : H = T ^ C₁)
    (b0 : 0 ≤ b) (hKω : 0 ≤ Kω) (hKg : 0 ≤ Kg) (hθ : 0 < θ)
    (hA : A = Cω + C₁ * ((R : ℝ) + 1) + δ * ((9 * R + 16 * (R * R) + 12 * R : ℕ) : ℝ))
    (hgs : T ^ (A + (N : ℝ) * n) * Real.exp (-(T ^ 2) / 4) ≤ 1) :
    b * ((Kω * T ^ Cω) * (8 * H * Real.exp (-H ^ 2 / 4)) *
        ((Kg * T ^ δ) ^ (9 * R) * (Kg * T ^ δ) ^ (16 * (R * R)) * (2 * (Kg * T ^ δ) ^ 12) ^ R)) *
        (1 + 9 * R * 3 ^ R) * (2 * ((6 + 52 / θ) * H) ^ R) ≤
      (Kω * 8 * Kg ^ (9 * R + 16 * (R * R) + 12 * R) * 2 ^ R * (1 + 9 * R * 3 ^ R) * 2 * (6 + 52 / θ) ^ R) *
        ((T ^ N : ℝ) ^ (-(n : ℝ))) * b := by
  have T0 : 0 < T := by linarith
  set P : ℕ := 9 * R + 16 * (R * R) + 12 * R with hP
  set K' := Kω * 8 * Kg ^ P * 2 ^ R * (1 + 9 * R * 3 ^ R) * 2 * (6 + 52 / θ) ^ R with hK'
  have K0 : 0 ≤ K' := by positivity
  have e1 : b * ((Kω * T ^ Cω) * (8 * H * Real.exp (-H ^ 2 / 4)) *
        ((Kg * T ^ δ) ^ (9 * R) * (Kg * T ^ δ) ^ (16 * (R * R)) * (2 * (Kg * T ^ δ) ^ 12) ^ R)) *
        (1 + 9 * R * 3 ^ R) * (2 * ((6 + 52 / θ) * H) ^ R) =
      b * K' * ((T ^ Cω * H ^ (R + 1) * (T ^ δ) ^ P) * Real.exp (-H ^ 2 / 4)) := by
    rw [hK', hP, mul_pow (6 + 52 / θ) H R]; ring
  have e2 : T ^ Cω * H ^ (R + 1) * (T ^ δ) ^ P = T ^ A := by
    rw [hH, hA, ← Real.rpow_natCast (T ^ C₁), ← Real.rpow_natCast (T ^ δ), ← Real.rpow_mul T0.le,
      ← Real.rpow_mul T0.le, ← Real.rpow_add T0, ← Real.rpow_add T0]
    push_cast; ring_nf
  have hTH : T ≤ H := by rw [hH]; exact Real.self_le_rpow_of_one_le hT hC
  have e3 : Real.exp (-H ^ 2 / 4) ≤ Real.exp (-(T ^ 2) / 4) := by
    apply Real.exp_le_exp.2; nlinarith
  have e4 : T ^ A * Real.exp (-(T ^ 2) / 4) ≤ (T ^ N : ℝ) ^ (-(n : ℝ)) := by
    have h1 : (T ^ N : ℝ) ^ (-(n : ℝ)) = (T ^ ((N : ℝ) * n))⁻¹ := by
      rw [← Real.rpow_natCast T N, ← Real.rpow_mul T0.le, mul_neg, Real.rpow_neg T0.le]
    have hp : 0 < T ^ ((N : ℝ) * n) := by positivity
    have key : T ^ ((N : ℝ) * n) * (T ^ A * Real.exp (-(T ^ 2) / 4)) ≤ 1 := by
      rw [Real.rpow_add T0] at hgs
      calc T ^ ((N : ℝ) * n) * (T ^ A * Real.exp (-(T ^ 2) / 4)) =
          T ^ A * T ^ ((N : ℝ) * n) * Real.exp (-(T ^ 2) / 4) := by ring
        _ ≤ 1 := hgs
    rw [h1]
    calc T ^ A * Real.exp (-(T ^ 2) / 4) = (T ^ ((N : ℝ) * n))⁻¹ * (T ^ ((N : ℝ) * n) * (T ^ A * Real.exp (-(T ^ 2) / 4))) := by
          field_simp
      _ ≤ (T ^ ((N : ℝ) * n))⁻¹ * 1 := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hp.le)
      _ = _ := mul_one _
  rw [e1, e2]
  calc b * K' * (T ^ A * Real.exp (-H ^ 2 / 4)) ≤ b * K' * (T ^ A * Real.exp (-(T ^ 2) / 4)) := by gcongr
    _ ≤ b * K' * (T ^ N : ℝ) ^ (-(n : ℝ)) := by gcongr
    _ = _ := by ring

end ArtinGaloisProofs.HorizontalEndsEstimate
