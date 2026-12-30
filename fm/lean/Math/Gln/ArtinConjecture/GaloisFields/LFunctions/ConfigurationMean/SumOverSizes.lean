import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.MassBound
set_option autoImplicit false
open MeasureTheory Complex Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation ArtinGalois.A9

theorem arith (R N : ℕ) (K₁ K₂ T σ C' C : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hT : 1 ≤ T) (hσ : 0 < σ)
    (hN : 10 * (C' + C + 1) / (7 * σ) ≤ N) :
    ∑ m ∈ Finset.range (R + 1), K₁ * T ^ C' * (T ^ N) ^ (-(m : ℝ) * σ) *
      (if m = 0 then 0 else K₂ * T ^ C * (T ^ N) ^ (σ * ((m : ℝ) / 5 + 1 / 10))) ≤ (R + 1) * (K₁ * K₂) / T := by
  have hT0 : 0 < T := by linarith
  have hpow : ∀ s : ℝ, (T ^ N) ^ s = T ^ ((N : ℝ) * s) := fun s => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
  have hNσ : 10 * (C' + C + 1) ≤ 7 * σ * N := by
    have h7 : 0 < 7 * σ := by positivity
    rw [div_le_iff₀ h7] at hN; linarith
  have key : ∀ m ∈ Finset.range (R + 1), K₁ * T ^ C' * (T ^ N) ^ (-(m : ℝ) * σ) *
      (if m = 0 then 0 else K₂ * T ^ C * (T ^ N) ^ (σ * ((m : ℝ) / 5 + 1 / 10))) ≤ K₁ * K₂ / T := by
    intro m _
    split_ifs with hm
    · rw [mul_zero]; positivity
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      rw [hpow, hpow]
      have e : K₁ * T ^ C' * T ^ ((N : ℝ) * (-(m : ℝ) * σ)) * (K₂ * T ^ C * T ^ ((N : ℝ) * (σ * ((m : ℝ) / 5 + 1 / 10)))) =
          K₁ * K₂ * T ^ (C' + (N : ℝ) * (-(m : ℝ) * σ) + C + (N : ℝ) * (σ * ((m : ℝ) / 5 + 1 / 10))) := by
        rw [Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_add hT0]; ring
      rw [e, div_eq_mul_inv (K₁ * K₂) T, ← Real.rpow_neg_one T]
      gcongr
      · have hNs : 0 ≤ (N : ℝ) * σ := by positivity
        nlinarith
  calc _ ≤ ∑ _m ∈ Finset.range (R + 1), K₁ * K₂ / T := Finset.sum_le_sum key
    _ = (R + 1) * (K₁ * K₂) / T := by simp; ring

end ArtinGaloisProofs.NonemptyConfigurationTerms
