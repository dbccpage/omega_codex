import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.RowTransform

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem alg {w p T L A B S C0 C1 K2 : ℝ} {M N : ℕ} (hw : 0 ≤ w) (hp : 0 ≤ p) (hT : 0 ≤ T) (hL : 1 ≤ L) (hA : 1 ≤ A) (hB : 1 ≤ B) (hS : 0 < S)
    (h0 : w * L ^ N ≤ C0 * (A * S * B) ^ M) (h1 : p * (B ^ M * A ^ (M + N)) ≤ C1) (h2 : T * S ^ M ≤ K2) : w * T * p * (L * A) ^ N ≤ C0 * C1 * K2 := by
  have pA : 0 < A := by linarith
  have pB : 0 < B := by linarith
  have pL : 0 < L := by linarith
  have q1 : 0 < (A * S * B) ^ M := by positivity
  have c0 : 0 ≤ C0 := by
    by_contra h
    have : C0 * (A * S * B) ^ M < 0 := mul_neg_of_neg_of_pos (not_le.1 h) q1
    have : 0 ≤ w * L ^ N := by positivity
    linarith
  have c1 : 0 ≤ C1 := le_trans (by positivity) h1
  have k1 : (w * L ^ N) * (p * (B ^ M * A ^ (M + N))) ≤ (C0 * (A * S * B) ^ M) * C1 := mul_le_mul h0 h1 (by positivity) (by positivity)
  have k2 : (w * L ^ N) * (p * (B ^ M * A ^ (M + N))) * T ≤ (C0 * (A * S * B) ^ M) * C1 * T := mul_le_mul_of_nonneg_right k1 hT
  have q2 : 0 < A ^ M * B ^ M := by positivity
  have k3 : (w * T * p * (L * A) ^ N) * (A ^ M * B ^ M) ≤ (C0 * C1 * K2) * (A ^ M * B ^ M) := by
    calc (w * T * p * (L * A) ^ N) * (A ^ M * B ^ M) = (w * L ^ N) * (p * (B ^ M * A ^ (M + N))) * T := by rw [mul_pow, pow_add]; ring
      _ ≤ (C0 * (A * S * B) ^ M) * C1 * T := k2
      _ = C0 * C1 * (T * S ^ M) * (A ^ M * B ^ M) := by rw [mul_pow, mul_pow]; ring
      _ ≤ (C0 * C1 * K2) * (A ^ M * B ^ M) := by
        apply mul_le_mul_of_nonneg_right _ q2.le
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact le_of_mul_le_mul_right k3 q2

theorem kb {κ d e Ca Cb : ℝ} {M : ℕ} (hκ : 0 ≤ κ) (hd : 0 < d) (ha : κ ≤ Ca * d ^ (-e - (M : ℝ))) (hb : κ ≤ Cb * d ^ (-e + (M : ℝ))) :
    κ * d ^ e * (d + d⁻¹) ^ M ≤ 2 ^ M * (Ca + Cb) := by
  have pE : 0 < d ^ e := Real.rpow_pos_of_pos hd e
  have pM : 0 < d ^ M := pow_pos hd M
  have e1 : d ^ (-e - (M : ℝ)) = (d ^ e)⁻¹ * (d ^ M)⁻¹ := by
    rw [Real.rpow_sub hd, Real.rpow_neg hd.le, Real.rpow_natCast]; rfl
  have e2 : d ^ (-e + (M : ℝ)) = (d ^ e)⁻¹ * d ^ M := by
    rw [Real.rpow_add hd, Real.rpow_neg hd.le, Real.rpow_natCast]
  rw [e1] at ha; rw [e2] at hb
  have a1 : κ * d ^ e * d ^ M ≤ Ca := by
    calc κ * d ^ e * d ^ M ≤ (Ca * ((d ^ e)⁻¹ * (d ^ M)⁻¹)) * d ^ e * d ^ M := by gcongr
      _ = Ca := by field_simp
  have b1 : κ * d ^ e * (d ^ M)⁻¹ ≤ Cb := by
    calc κ * d ^ e * (d ^ M)⁻¹ ≤ (Cb * ((d ^ e)⁻¹ * d ^ M)) * d ^ e * (d ^ M)⁻¹ := by gcongr
      _ = Cb := by field_simp
  have s1 : (d + d⁻¹) ^ M = (d ^ M)⁻¹ * (1 + d ^ 2) ^ M := by
    rw [← inv_pow, ← mul_pow]; congr 1; field_simp; ring
  have s2 : (1 + d ^ 2) ^ M ≤ 2 ^ M * (1 + (d ^ 2) ^ M) := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.pw _ (by positivity) M
  have s3 : (d + d⁻¹) ^ M ≤ 2 ^ M * ((d ^ M)⁻¹ + d ^ M) := by
    rw [s1]
    calc (d ^ M)⁻¹ * (1 + d ^ 2) ^ M ≤ (d ^ M)⁻¹ * (2 ^ M * (1 + (d ^ 2) ^ M)) := by gcongr
      _ = 2 ^ M * ((d ^ M)⁻¹ + d ^ M) := by rw [← pow_mul, mul_comm 2 M, pow_mul]; field_simp
  calc κ * d ^ e * (d + d⁻¹) ^ M ≤ κ * d ^ e * (2 ^ M * ((d ^ M)⁻¹ + d ^ M)) := by gcongr
    _ = 2 ^ M * (κ * d ^ e * d ^ M + κ * d ^ e * (d ^ M)⁻¹) := by ring
    _ ≤ 2 ^ M * (Ca + Cb) := by gcongr

end GeneralLinearForms.Proofs₂.PartialFourierIntegrability
