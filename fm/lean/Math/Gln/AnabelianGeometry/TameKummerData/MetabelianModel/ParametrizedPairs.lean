import Gln.AnabelianGeometry.TameKummerData.MetabelianModel.Conjugation

namespace TameKummerData
namespace G5Data

variable {R : Type} [CommRing R] (D : G5Data R)

def parametrizedPair (s : R) : D.Pr × D.Pr :=
  ((1, (D.e1 * s) • D.kernelSpanningVector), (1, (-(((D.T0⁻¹ : Rˣ) : R) * D.e0 * s)) • D.kernelSpanningVector))

theorem quotientCoordinate_lin_eq_mu_mul (b : D.Pr × D.Pr) (h : D.lin b D.xy.2 = D.xy.2) (m : Fin 2 → R) :
    D.QuotientCoordinate₂ (D.lin b m) = D.mu b * D.QuotientCoordinate₂ m := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [magnusPair_lin_apply_zero, xy_snd_apply_zero, xy_snd_apply_one] at h0
  rw [magnusPair_lin_apply_one, xy_snd_apply_zero, xy_snd_apply_one] at h1
  simp only [mu, QuotientCoordinate₂, magnusPair_lin_apply_zero, magnusPair_lin_apply_one, dx_apply_zero, dx_apply_one]
  linear_combination m 1 * ((D.T0⁻¹ : Rˣ) : R) * h0 - m 1 * ((D.T0⁻¹ : Rˣ) : R) ^ 2 * h1 +
    (-(m 1) * D.e1 * b.2.2 0 + m 1 * ((D.T0⁻¹ : Rˣ) : R) * D.e1 * b.2.2 1) * D.T0_mul_inv_T0

theorem fixesProductOfGenerators_parametrizedPair (s : R) : D.FixesProductOfGenerators (D.parametrizedPair s) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · simp only [parametrizedPair, pa_map_smul, pa_kernelSpanningVector, mul_zero]
  · simp only [parametrizedPair, pa_map_smul, pa_kernelSpanningVector, mul_zero]
  · refine Prod.ext rfl ?_
    show D.lin (D.parametrizedPair s) D.xy.2 = D.xy.2
    apply fin_two_vec_ext
    · rw [magnusPair_lin_apply_zero, xy_snd_apply_zero, xy_snd_apply_one]
      simp only [parametrizedPair, Pi.smul_apply, smul_eq_mul, kernelSpanningVector_zero, kernelSpanningVector_one]
      linear_combination (-(D.e0 * D.e1 ^ 2 * s)) * D.T0_mul_inv_T0
    · rw [magnusPair_lin_apply_one, xy_snd_apply_zero, xy_snd_apply_one]
      simp only [parametrizedPair, Pi.smul_apply, smul_eq_mul, kernelSpanningVector_zero, kernelSpanningVector_one]
      linear_combination (D.e0 ^ 2 * D.e1 * s) * D.T0_mul_inv_T0

theorem mu_parametrizedPair (s : R) : D.mu (D.parametrizedPair s) = 1 - D.T1 * D.e0 * D.e1 * D.e2 * s := by
  simp only [mu, QuotientCoordinate₂, magnusPair_lin_apply_zero, magnusPair_lin_apply_one, dx_apply_zero, dx_apply_one, parametrizedPair, Pi.smul_apply, smul_eq_mul,
    kernelSpanningVector_zero, kernelSpanningVector_one]
  linear_combination (D.e0 * D.e1 * s) * D.g5_key

theorem mu_parametrizedPair_zero : D.mu (D.parametrizedPair 0) = 1 := by rw [mu_parametrizedPair]; ring

theorem be_parametrizedPair_zero (g : D.Pr) : D.be (D.parametrizedPair 0) g = g := by
  refine Prod.ext rfl (fin_two_vec_ext ?_ ?_) <;> simp [be, magnusPair_lin_apply_zero, magnusPair_lin_apply_one, parametrizedPair]

theorem exists_eq_parametrizedPair [IsDomain R] (hc : D.Coprime) (b : D.Pr × D.Pr) (hb : D.FixesProductOfGenerators b) :
    ∃ s, b = D.parametrizedPair s := by
  obtain ⟨⟨u1, β⟩, ⟨u2, γ⟩⟩ := b
  obtain ⟨⟨hu1, hβ⟩, ⟨hu2, hγ⟩, hx⟩ := hb
  simp only at hu1 hu2 hβ hγ
  subst hu1 hu2
  obtain ⟨s, rfl⟩ := D.exists_smul_kernelSpanningVector_of_pa_eq_zero hc β hβ
  obtain ⟨t, rfl⟩ := D.exists_smul_kernelSpanningVector_of_pa_eq_zero hc γ hγ
  have h0 := congrFun (congrArg Prod.snd hx) 0
  change D.lin _ D.xy.2 0 = D.xy.2 0 at h0
  rw [magnusPair_lin_apply_zero, xy_snd_apply_zero, xy_snd_apply_one] at h0
  simp only [Pi.smul_apply, smul_eq_mul, kernelSpanningVector_zero] at h0
  have hA : D.e1 * (D.e0 * s + D.T0 * D.e1 * t) = 0 := by linear_combination h0
  have hB : D.e0 * s + D.T0 * D.e1 * t = 0 := (mul_eq_zero.mp hA).resolve_left hc.e1_ne
  obtain ⟨s', hs'⟩ := hc.e1_e0 s ⟨-(D.T0 * t), by linear_combination hB⟩
  have hC : D.e1 * (D.e0 * s' + D.T0 * t) = 0 := by linear_combination hB - D.e0 * hs'
  have hD : D.e0 * s' + D.T0 * t = 0 := (mul_eq_zero.mp hC).resolve_left hc.e1_ne
  have hE : t = -(((D.T0⁻¹ : Rˣ) : R) * D.e0 * s') := by
    linear_combination ((D.T0⁻¹ : Rˣ) : R) * hD - t * D.T0_mul_inv_T0
  refine ⟨s', ?_⟩
  rw [hs', hE]; rfl

theorem NN_mu_of_fixesProductOfGenerators [IsDomain R] (hc : D.Coprime) (b : D.Pr × D.Pr) (hb : D.FixesProductOfGenerators b) :
    D.NN (D.mu b) := by
  obtain ⟨s, rfl⟩ := D.exists_eq_parametrizedPair hc b hb
  exact ⟨-(D.T1 * s), by rw [mu_parametrizedPair]; ring⟩

theorem exists_fixesProductOfGenerators_mu_eq (r : R) (hr : D.NN r) : ∃ b, D.FixesProductOfGenerators b ∧ D.mu b = r := by
  obtain ⟨k, rfl⟩ := hr
  refine ⟨D.parametrizedPair (-(((D.T1⁻¹ : Rˣ) : R) * k)), D.fixesProductOfGenerators_parametrizedPair _, ?_⟩
  rw [mu_parametrizedPair]; linear_combination (D.e0 * D.e1 * D.e2 * k) * D.T1_mul_inv_T1

theorem eq_of_fixesProductOfGenerators_of_mu_eq [IsDomain R] (hc : D.Coprime) (b c : D.Pr × D.Pr) (hb : D.FixesProductOfGenerators b) (hc' : D.FixesProductOfGenerators c)
    (h : D.mu b = D.mu c) : b = c := by
  obtain ⟨s, rfl⟩ := D.exists_eq_parametrizedPair hc b hb
  obtain ⟨t, rfl⟩ := D.exists_eq_parametrizedPair hc c hc'
  rw [mu_parametrizedPair, mu_parametrizedPair] at h
  have hK : (D.T1 : R) * D.e0 * D.e1 * D.e2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero D.T1.ne_zero hc.e0_ne) hc.e1_ne) hc.e2_ne
  have : s = t := mul_left_cancel₀ hK (by linear_combination -h)
  rw [this]

end G5Data
end TameKummerData
