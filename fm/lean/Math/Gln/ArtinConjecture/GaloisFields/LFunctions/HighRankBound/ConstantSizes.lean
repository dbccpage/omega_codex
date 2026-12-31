import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.RemainingPowers
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma Q_facts {τ KM0 C' Kk y e₂ : ℝ} {R : ℕ} (hτ : 1 ≤ τ) (hKM0 : 0 ≤ KM0) (hKk : 0 ≤ Kk) (hy : 0 < y)
    (he₂ : 0 ≤ e₂) :
    let Qc := (KM0 + 1) * (Kk / (3 * y) + 1) * ((R : ℝ) + 2)
    let Q := Qc * τ ^ (max C' 0 + 3 * e₂ * y)
    let L3 := (τ ^ e₂) ^ (3 * y) * (Kk / (3 * y))
    1 ≤ Q ∧ KM0 * τ ^ C' + 1 ≤ Q ∧ KM0 * τ ^ C' ≤ Q ∧ (KM0 * τ ^ C' + 1) * L3 ≤ Q ∧
      ((R : ℝ) + 1) * (KM0 * τ ^ C') * L3 ≤ Q ∧ (R : ℝ) + 1 ≤ Q ∧ 0 ≤ L3 := by
  intro Qc Q L3
  have hτ0 : 0 < τ := by linarith
  set u1 := τ ^ (max C' 0) with hu1
  set u2 := τ ^ (3 * e₂ * y) with hu2
  have hu1' : 1 ≤ u1 := Real.one_le_rpow hτ (le_max_right _ _)
  have hu2' : 1 ≤ u2 := Real.one_le_rpow hτ (by positivity)
  have hC : τ ^ C' ≤ u1 := Real.rpow_le_rpow_of_exponent_le hτ (le_max_left _ _)
  have hC0 : 0 ≤ τ ^ C' := by positivity
  have hQ : Q = Qc * (u1 * u2) := by
    show Qc * τ ^ (max C' 0 + 3 * e₂ * y) = _
    rw [Real.rpow_add hτ0]
  have hL3 : L3 = u2 * (Kk / (3 * y)) := by
    show (τ ^ e₂) ^ (3 * y) * (Kk / (3 * y)) = _
    rw [← Real.rpow_mul hτ0.le, hu2]; ring_nf
  set k := Kk / (3 * y) with hk
  have hk0 : 0 ≤ k := by positivity
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hu12 : 1 ≤ u1 * u2 := one_le_mul_of_one_le_of_one_le hu1' hu2'
  have hQc : Qc = (KM0 + 1) * (k + 1) * ((R : ℝ) + 2) := rfl
  have hQc1 : 1 ≤ Qc := by
    rw [hQc]
    have : 1 ≤ (KM0 + 1) * (k + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le this (by linarith)
  have hKν : KM0 * τ ^ C' + 1 ≤ (KM0 + 1) * u1 := by nlinarith
  have hKM : KM0 * τ ^ C' ≤ (KM0 + 1) * u1 := by nlinarith
  have norms_le_uniformBound : (KM0 + 1) * u1 ≤ Q := by
    rw [hQ, hQc]
    have h1 : (KM0 + 1) * u1 ≤ (KM0 + 1) * u1 * ((k + 1) * ((R : ℝ) + 2) * u2) := by
      apply le_mul_of_one_le_right (by positivity)
      have : 1 ≤ (k + 1) * ((R : ℝ) + 2) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      exact one_le_mul_of_one_le_of_one_le this hu2'
    calc (KM0 + 1) * u1 ≤ (KM0 + 1) * u1 * ((k + 1) * ((R : ℝ) + 2) * u2) := h1
      _ = _ := by ring
  refine ⟨by rw [hQ]; exact one_le_mul_of_one_le_of_one_le hQc1 hu12, hKν.trans norms_le_uniformBound, hKM.trans norms_le_uniformBound, ?_, ?_, ?_,
    by rw [hL3]; positivity⟩
  · rw [hL3, hQ, hQc]
    calc (KM0 * τ ^ C' + 1) * (u2 * k) ≤ ((KM0 + 1) * u1) * (u2 * k) := by gcongr
      _ ≤ (KM0 + 1) * (k + 1) * ((R : ℝ) + 2) * (u1 * u2) := by
        have : (KM0 + 1) * u1 * (u2 * k) = (KM0 + 1) * (u1 * u2) * k := by ring
        rw [this]
        have h2 : k ≤ (k + 1) * ((R : ℝ) + 2) := by nlinarith
        have h3 : 0 ≤ (KM0 + 1) * (u1 * u2) := by positivity
        calc (KM0 + 1) * (u1 * u2) * k ≤ (KM0 + 1) * (u1 * u2) * ((k + 1) * ((R : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left h2 h3
          _ = _ := by ring
  · rw [hL3, hQ, hQc]
    calc ((R : ℝ) + 1) * (KM0 * τ ^ C') * (u2 * k) ≤ ((R : ℝ) + 2) * ((KM0 + 1) * u1) * (u2 * k) := by
          gcongr; linarith
      _ ≤ (KM0 + 1) * (k + 1) * ((R : ℝ) + 2) * (u1 * u2) := by
        have : ((R : ℝ) + 2) * ((KM0 + 1) * u1) * (u2 * k) = ((R : ℝ) + 2) * (KM0 + 1) * (u1 * u2) * k := by ring
        rw [this]
        have h3 : 0 ≤ ((R : ℝ) + 2) * (KM0 + 1) * (u1 * u2) := by positivity
        calc ((R : ℝ) + 2) * (KM0 + 1) * (u1 * u2) * k ≤ ((R : ℝ) + 2) * (KM0 + 1) * (u1 * u2) * (k + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) h3
          _ = _ := by ring
  · rw [hQ, hQc]
    have : (R : ℝ) + 1 ≤ (R : ℝ) + 2 := by linarith
    have h4 : 1 ≤ (KM0 + 1) * (k + 1) * (u1 * u2) := by
      have : 1 ≤ (KM0 + 1) * (k + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      exact one_le_mul_of_one_le_of_one_le this hu12
    calc (R : ℝ) + 1 ≤ ((R : ℝ) + 2) * 1 := by linarith
      _ ≤ ((R : ℝ) + 2) * ((KM0 + 1) * (k + 1) * (u1 * u2)) := by gcongr
      _ = _ := by ring

end ArtinGaloisProofs.A6High
