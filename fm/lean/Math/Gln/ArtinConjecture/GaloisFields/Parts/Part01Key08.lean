import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key05
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key06
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key07
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem smoothing_eq_convolution₂ (Z : Fix k r) (β u : RamanujanSelberg.G k r → ℂ) : Z.R β u = cv Z.μ u (fun y => β y⁻¹) := by
  funext g
  haveI := Z.h
  show ∫ h, β h * u (g * h) ∂Z.μ = ∫ h, u h * β ((h⁻¹ * g)⁻¹) ∂Z.μ
  rw [← integral_mul_left_eq_self (fun h => u h * β ((h⁻¹ * g)⁻¹)) g]
  congr 1
  funext h
  rw [mul_comm]
  congr 2
  group

theorem R_mul_right (Z : Fix k r) (β u : RamanujanSelberg.G k r → ℂ) (c : RamanujanSelberg.G k r) (hβ : ∀ y, β (c⁻¹ * y) = β y) (g : RamanujanSelberg.G k r) :
    Z.R β u (g * c) = Z.R β u g := by
  haveI := Z.h
  show ∫ h, β h * u (g * c * h) ∂Z.μ = ∫ h, β h * u (g * h) ∂Z.μ
  calc ∫ h, β h * u (g * c * h) ∂Z.μ = ∫ h, β (c⁻¹ * (c * h)) * u (g * (c * h)) ∂Z.μ := by
        simp only [inv_mul_cancel_left, mul_assoc]
    _ = ∫ h, β (c⁻¹ * h) * u (g * h) ∂Z.μ := integral_mul_left_eq_self (fun h => β (c⁻¹ * h) * u (g * h)) c
    _ = ∫ h, β h * u (g * h) ∂Z.μ := by simp_rw [hβ]

theorem ae_right (Z : Fix k r) [Z.μ.IsMulRightInvariant] {F F' : RamanujanSelberg.G k r → ℂ} (h : F =ᵐ[Z.μ] F') (c : RamanujanSelberg.G k r) :
    (fun g => F (g * c)) =ᵐ[Z.μ] fun g => F' (g * c) :=
  (measurePreserving_mul_right Z.μ c).quasiMeasurePreserving.ae_eq h

theorem ae_left (Z : Fix k r) {F F' : RamanujanSelberg.G k r → ℂ} (h : F =ᵐ[Z.μ] F') (c : RamanujanSelberg.G k r) :
    (fun g => F (c * g)) =ᵐ[Z.μ] fun g => F' (c * g) := by
  haveI := Z.h
  exact (measurePreserving_mul_left Z.μ c).quasiMeasurePreserving.ae_eq h

theorem convolution_congr_ae (Z : Fix k r) {u u' : RamanujanSelberg.G k r → ℂ} (h : u =ᵐ[Z.μ] u') (φ : RamanujanSelberg.G k r → ℂ) :
    cv Z.μ u φ = cv Z.μ u' φ := by
  funext g
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

theorem convolution_eq_integral_mul_left (Z : Fix k r) (u φ : RamanujanSelberg.G k r → ℂ) (y : RamanujanSelberg.G k r) :
    cv Z.μ u φ y = ∫ h, u (y * h) * φ h⁻¹ ∂Z.μ := by
  haveI := Z.h
  rw [cv, ← integral_mul_left_eq_self (fun h => u h * φ (h⁻¹ * y)) y]
  congr 1
  funext h
  congr 2
  group

theorem norm_convolution_le_mul_setIntegral (Z : Fix k r) (u φ : RamanujanSelberg.G k r → ℂ) {M : ℝ} (hM : ∀ y, ‖φ y‖ ≤ M) {T : Set (RamanujanSelberg.G k r)}
    (hT : (tsupport φ)⁻¹ ⊆ T) (hTm : MeasurableSet T) (y : RamanujanSelberg.G k r)
    (hi : IntegrableOn (fun h => u (y * h)) T Z.μ) : ‖cv Z.μ u φ y‖ ≤ M * ∫ h in T, ‖u (y * h)‖ ∂Z.μ := by
  rw [convolution_eq_integral_mul_left]
  have hg : Integrable (T.indicator fun h => M * ‖u (y * h)‖) Z.μ :=
    (integrable_indicator_iff hTm).2 (hi.norm.const_mul M)
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun h => ?_)).trans_eq ?_
  · by_cases hh : h ∈ T
    · rw [indicator_of_mem hh, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · have h0 : φ h⁻¹ = 0 := image_eq_zero_of_notMem_tsupport fun hs => hh (hT (by simpa using hs))
      rw [h0, mul_zero, norm_zero, indicator_of_notMem hh]
  · rw [integral_indicator hTm, integral_const_mul]

theorem shift (Z : Fix k r) (F : RamanujanSelberg.G k r → ℝ) (c : RamanujanSelberg.G k r) {T : Set (RamanujanSelberg.G k r)} (hTm : MeasurableSet T) :
    ∫ h in T, F (c * h) ∂Z.μ = ∫ h in c • T, F h ∂Z.μ := by
  haveI := Z.h
  rw [← integral_indicator hTm, ← integral_indicator (hTm.const_smul c),
    ← integral_mul_left_eq_self (fun h => (c • T).indicator F h) c]
  congr 1
  funext h
  by_cases hh : h ∈ T
  · rw [indicator_of_mem hh, indicator_of_mem (show c * h ∈ c • T from smul_mem_smul_set hh)]
  · rw [indicator_of_notMem hh, indicator_of_notMem (show c * h ∉ c • T from fun hc => hh (smul_mem_smul_set_iff.1 hc))]

end ArtinGaloisProofs.BoundedMeasurableKey
