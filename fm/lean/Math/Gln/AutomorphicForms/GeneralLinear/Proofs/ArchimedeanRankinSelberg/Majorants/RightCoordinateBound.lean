import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftTorusBound

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightMajorant

theorem coord (u : ℝ) (hu : 0 < u) (d c₀ r₁ Nt L : ℕ) (hd : 1 ≤ d) (x e' δ : ℝ)
    (hx : x = e' + ((c₀ + r₁ : ℕ) : ℝ) / d + δ) (h0 : 0 ≤ δ) (h1 : δ ≤ L) :
    (u ^ c₀)⁻¹ * ((1 + u) ^ (Nt + 2 * r₁ + d * L))⁻¹ * ((1 + u) ^ 2 * u⁻¹) ^ r₁ * (u ^ d) ^ x ≤
      (u ^ d) ^ e' * ((1 + u) ^ Nt)⁻¹ := by
  have hm : 0 < u ^ d := pow_pos hu d
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have k0 : (u ^ d) ^ (((c₀ + r₁ : ℕ) : ℝ) / d) = u ^ (c₀ + r₁) := by
    rw [← Real.rpow_natCast u d, ← Real.rpow_mul hu.le, mul_div_cancel₀ _ hd0, Real.rpow_natCast]
  have k1 : (u ^ d) ^ x = (u ^ d) ^ e' * u ^ (c₀ + r₁) * (u ^ d) ^ δ := by
    rw [hx, Real.rpow_add hm, Real.rpow_add hm, k0]
  have k2 : (u ^ d) ^ δ ≤ (1 + u) ^ (d * L) :=
    calc (u ^ d) ^ δ ≤ ((1 + u) ^ d) ^ δ := Real.rpow_le_rpow hm.le (by gcongr; linarith) h0
      _ ≤ ((1 + u) ^ d) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith)) h1
      _ = _ := by rw [Real.rpow_natCast, ← pow_mul]
  have hA : 0 ≤ (u ^ d) ^ e' := Real.rpow_nonneg hm.le _
  rw [k1]
  generalize (u ^ d) ^ e' = A at *
  generalize (u ^ d) ^ δ = Dl at *
  have hp : 0 < 1 + u := by linarith
  have e : (u ^ c₀)⁻¹ * ((1 + u) ^ (Nt + 2 * r₁ + d * L))⁻¹ * ((1 + u) ^ 2 * u⁻¹) ^ r₁ * (A * u ^ (c₀ + r₁) * Dl) =
      A * ((1 + u) ^ Nt)⁻¹ * (Dl / (1 + u) ^ (d * L)) := by
    rw [pow_add, pow_add, pow_add, mul_pow, inv_pow, ← pow_mul]
    field_simp
  rw [e]
  have : Dl / (1 + u) ^ (d * L) ≤ 1 := (div_le_one (by positivity)).2 k2
  calc A * ((1 + u) ^ Nt)⁻¹ * (Dl / (1 + u) ^ (d * L)) ≤ A * ((1 + u) ^ Nt)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

end GeneralLinearForms.Proofs₂.RightMajorant
