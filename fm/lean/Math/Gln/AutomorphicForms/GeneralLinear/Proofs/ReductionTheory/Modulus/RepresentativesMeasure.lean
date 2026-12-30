import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Modulus.UnfoldingIdentities

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicUnipotentModulus

variable {X : Type} [Group X] [MeasurableSpace X] [MeasurableMul₂ X] [MeasurableInv X]

theorem tsum_one {Γ : Type} (ρ : Γ → X) (S : Set X) (z : X) (h : ∃! γ, ρ γ * z ∈ S) :
    ∑' γ, S.indicator (1 : X → ℝ≥0∞) (ρ γ * z) = 1 := by
  obtain ⟨γ0, h0, hu⟩ := h
  rw [tsum_eq_single γ0]
  · simp [h0]
  · intro γ hγ
    rw [Set.indicator_of_notMem (fun h => hγ (hu γ h))]

theorem fd_eq (ν : Measure X) {Γ : Type} [Group Γ] [Countable Γ] (ρ : Γ →* X)
    (hinv : ∀ γ, ν.map (ρ γ * ·) = ν) (P : X → Prop) (hP : ∀ᵐ z ∂ν, P z) (S B : Set X)
    (hSm : MeasurableSet S) (hBm : MeasurableSet B) (hS : ∀ z, P z → ∃! γ, ρ γ * z ∈ S)
    (hB : ∀ z, P z → ∃! γ, ρ γ * z ∈ B) : ν S = ν B := by
  have mS : Measurable (S.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hSm
  have mB : Measurable (B.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hBm
  have term : ∀ γ : Γ, ∫⁻ z, S.indicator 1 z * B.indicator 1 (ρ γ * z) ∂ν =
      ∫⁻ z, B.indicator 1 z * S.indicator 1 (ρ γ⁻¹ * z) ∂ν := by
    intro γ
    have hm : Measurable fun w => B.indicator (1 : X → ℝ≥0∞) w * S.indicator 1 (ρ γ⁻¹ * w) :=
      mB.mul (mS.comp (measurable_const_mul _))
    conv_rhs => rw [← hinv γ]
    rw [lintegral_map hm (measurable_const_mul _)]
    congr 1; funext z
    rw [map_inv, inv_mul_cancel_left, mul_comm]
  calc ν S = ∫⁻ z, S.indicator 1 z ∂ν := (lintegral_indicator_one hSm).symm
    _ = ∫⁻ z, S.indicator 1 z * ∑' γ, B.indicator 1 (ρ γ * z) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hP] with z hz
        rw [tsum_one ρ B z (hB z hz), mul_one]
    _ = ∑' γ, ∫⁻ z, S.indicator 1 z * B.indicator 1 (ρ γ * z) ∂ν := by
        simp_rw [← ENNReal.tsum_mul_left]
        exact lintegral_tsum fun γ => (mS.mul (mB.comp (measurable_const_mul _))).aemeasurable
    _ = ∑' γ, ∫⁻ z, B.indicator 1 z * S.indicator 1 (ρ γ⁻¹ * z) ∂ν := by
        congr 1; funext γ; exact term γ
    _ = ∫⁻ z, B.indicator 1 z * ∑' γ, S.indicator 1 (ρ γ⁻¹ * z) ∂ν := by
        simp_rw [← ENNReal.tsum_mul_left]
        exact (lintegral_tsum fun γ => (mB.mul (mS.comp (measurable_const_mul _))).aemeasurable).symm
    _ = ∫⁻ z, B.indicator 1 z ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hP] with z hz
        have e : ∑' γ, S.indicator (1 : X → ℝ≥0∞) (ρ γ⁻¹ * z) = ∑' γ, S.indicator 1 (ρ γ * z) :=
          (Equiv.inv Γ).tsum_eq (fun γ => S.indicator (1 : X → ℝ≥0∞) (ρ γ * z))
        rw [e, tsum_one ρ S z (hS z hz), mul_one]
    _ = ν B := lintegral_indicator_one hBm

end GeneralLinearForms.Proofs₂.AdelicUnipotentModulus
