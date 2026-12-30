import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.LineWeightBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

lemma TB_le_add_pow {Kν εM KM Xp Lk Bd σ₁ Q : ℝ} {R k A : ℕ} (hk : k ≤ 2 * A) (hQ1 : 1 ≤ Q) (hKν : 0 ≤ Kν)
    (hKνQ : Kν ≤ Q) (hKM : 0 ≤ KM) (hεM : 0 ≤ εM) (hBd : 0 ≤ Bd) (hLk : 0 ≤ Lk) (hKL : Kν * Lk ≤ Q)
    (hRKL : ((R : ℝ) + 1) * KM * Lk ≤ Q) (hRQ : (R : ℝ) + 1 ≤ Q) (hKMQ : KM ≤ Q) (hX : 0 ≤ Xp ^ (-((R + 1 : ℕ) : ℝ) * σ₁)) :
    SignTermBound Kν εM KM Xp Lk Bd σ₁ R k ≤
      (2 * A + 1) * εM * Bd * Q ^ (2 * A + 1) + Bd * Q ^ (2 * A + 2) * Xp ^ (-((R + 1 : ℕ) : ℝ) * σ₁) := by
  unfold SignTermBound
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : (Kν * Lk) ^ k ≤ Q ^ (2 * A) :=
    (pow_le_pow_left₀ (by positivity) hKL k).trans (pow_le_pow_right₀ hQ1 hk)
  have h2 : (((R : ℝ) + 1) * KM * Lk) ^ k ≤ Q ^ (2 * A) :=
    (pow_le_pow_left₀ (by positivity) hRKL k).trans (pow_le_pow_right₀ hQ1 hk)
  have hk' : (k : ℝ) ≤ 2 * A := by exact_mod_cast hk
  have t1 : Kν * (εM * Bd * k * (Kν * Lk) ^ k) ≤ 2 * A * εM * Bd * Q ^ (2 * A + 1) := by
    calc Kν * (εM * Bd * k * (Kν * Lk) ^ k) ≤ Q * (εM * Bd * (2 * A) * Q ^ (2 * A)) := by
          apply mul_le_mul hKνQ _ (by positivity) hQ0
          apply mul_le_mul (mul_le_mul_of_nonneg_left hk' (by positivity)) h1 (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have t2 : εM * (Bd * (Kν * Lk) ^ k) ≤ εM * Bd * Q ^ (2 * A + 1) := by
    calc εM * (Bd * (Kν * Lk) ^ k) ≤ εM * (Bd * Q ^ (2 * A)) := by gcongr
      _ ≤ εM * (Bd * Q ^ (2 * A + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hεM
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega)) hBd
      _ = _ := by ring
  have t3 : ((R : ℝ) + 1) * (KM * (Bd * (((R : ℝ) + 1) * KM * Lk) ^ k) * Xp ^ (-((R + 1 : ℕ) : ℝ) * σ₁)) ≤
      Bd * Q ^ (2 * A + 2) * Xp ^ (-((R + 1 : ℕ) : ℝ) * σ₁) := by
    calc ((R : ℝ) + 1) * (KM * (Bd * (((R : ℝ) + 1) * KM * Lk) ^ k) * Xp ^ (-((R + 1 : ℕ) : ℝ) * σ₁)) ≤
        Q * (Q * (Bd * Q ^ (2 * A)) * Xp ^ (-((R + 1 : ℕ) : ℝ) * σ₁)) := by
          apply mul_le_mul hRQ _ (by positivity) hQ0
          apply mul_le_mul_of_nonneg_right _ hX
          exact mul_le_mul hKMQ (mul_le_mul_of_nonneg_left h2 hBd) (by positivity) hQ0
      _ = _ := by rw [pow_succ, pow_succ]; ring
  push_cast at t3 ⊢
  linarith

end ArtinGaloisProofs.A6High
