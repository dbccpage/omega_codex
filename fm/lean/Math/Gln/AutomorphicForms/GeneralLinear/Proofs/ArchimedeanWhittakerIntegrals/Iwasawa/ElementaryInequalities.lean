import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.RootProductBound

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDeterminantBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

lemma arith (w a T G h B K₂ c₁ : ℝ) (N s r M' e u : ℕ) (hw : 0 ≤ w) (ha : 1 ≤ a) (hT : 1 ≤ T) (hG : 1 ≤ G) (hK₂ : 0 ≤ K₂) (h0 : 0 ≤ h)
    (H1 : w * G ^ (e * (N + s * r)) ≤ |B| * T ^ M' * h ^ r) (H2 : h ≤ K₂ * (T * a) ^ s) (H3 : a ≤ c₁ * G ^ e * T ^ u) :
    w * a ^ N ≤ |B| * K₂ ^ r * c₁ ^ (N + s * r) * T ^ (M' + s * r + u * (N + s * r)) := by
  have a0 : 0 ≤ a := by linarith
  have T0 : 0 ≤ T := by linarith
  have A1 : h ^ r ≤ K₂ ^ r * (T * a) ^ (s * r) := by
    calc h ^ r ≤ (K₂ * (T * a) ^ s) ^ r := pow_le_pow_left₀ h0 H2 r
      _ = _ := by rw [mul_pow, pow_mul]
  have A2 : a ^ (N + s * r) ≤ c₁ ^ (N + s * r) * G ^ (e * (N + s * r)) * T ^ (u * (N + s * r)) := by
    calc a ^ (N + s * r) ≤ (c₁ * G ^ e * T ^ u) ^ (N + s * r) := pow_le_pow_left₀ a0 H3 _
      _ = _ := by rw [mul_pow, mul_pow, pow_mul, pow_mul]
  refine le_of_mul_le_mul_right ?_ (pow_pos (lt_of_lt_of_le one_pos hG) (e * (N + s * r)))
  calc w * a ^ N * G ^ (e * (N + s * r)) = (w * G ^ (e * (N + s * r))) * a ^ N := by ring
    _ ≤ (|B| * T ^ M' * h ^ r) * a ^ N := mul_le_mul_of_nonneg_right H1 (pow_nonneg a0 _)
    _ ≤ (|B| * T ^ M' * (K₂ ^ r * (T * a) ^ (s * r))) * a ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left A1 (by positivity)) (pow_nonneg a0 _)
    _ = |B| * K₂ ^ r * T ^ (M' + s * r) * a ^ (N + s * r) := by rw [mul_pow]; ring
    _ ≤ |B| * K₂ ^ r * T ^ (M' + s * r) * (c₁ ^ (N + s * r) * G ^ (e * (N + s * r)) * T ^ (u * (N + s * r))) :=
        mul_le_mul_of_nonneg_left A2 (by positivity)
    _ = _ := by ring

lemma four (R p δ q : ℝ) (hR : 1 ≤ R) (hp : 1 ≤ p) (hδ : 1 ≤ δ) (hq : 1 ≤ q) :
    R ≤ R * p * δ * q ∧ p * δ ≤ R * p * δ * q ∧ δ ≤ R * p * δ * q ∧ q ≤ R * p * δ * q ∧ 1 ≤ R * p * δ * q := by
  have h1 : 1 ≤ R * p := one_le_mul_of_one_le_of_one_le hR hp
  have h2 : 1 ≤ R * p * δ := one_le_mul_of_one_le_of_one_le h1 hδ
  have h3 : R * p * δ ≤ R * p * δ * q := le_mul_of_one_le_right (by linarith) hq
  have h4 : R ≤ R * p := le_mul_of_one_le_right (by linarith) hp
  have h5 : R * p ≤ R * p * δ := le_mul_of_one_le_right (by linarith) hδ
  have h6 : δ ≤ R * p * δ := le_mul_of_one_le_left (by linarith) h1
  have h7 : p * δ ≤ R * p * δ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hR
  exact ⟨by linarith, by linarith, by linarith, le_mul_of_one_le_left (by linarith) h2, by linarith⟩

lemma dl (u : ℝ) (hu : 0 < u) (d : ℕ) (hd : 0 < d) : 1 ≤ u ^ d + (u ^ d)⁻¹ ∧ u ≤ u ^ d + (u ^ d)⁻¹ := by
  have hp : 0 < u ^ d := pow_pos hu d
  have hi : 0 < (u ^ d)⁻¹ := inv_pos.mpr hp
  rcases le_total 1 u with h | h
  · have := le_self_pow₀ h hd.ne'
    exact ⟨by linarith, by linarith⟩
  · have : 1 ≤ (u ^ d)⁻¹ := (one_le_inv₀ hp).mpr (pow_le_one₀ hu.le h)
    exact ⟨by linarith, by linarith⟩

end GeneralLinearForms.Proofs₂.IwasawaDeterminantBound
