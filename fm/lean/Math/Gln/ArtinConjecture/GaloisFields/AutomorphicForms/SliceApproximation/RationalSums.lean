import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.L2ConvolutionBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.WhittakerCoefficientLinear
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def RationalTranslateSum (A : RamanujanSelberg.G k r → ℂ) (u : AdelicUpperUnipotent k r) (x : RamanujanSelberg.G k r) : ℂ := ∑' a : RationalGeneralLinear k r, A (u.1⁻¹ * a.1 * x)

def adelicConvolution (μ : Measure (RamanujanSelberg.G k r)) (A φ : RamanujanSelberg.G k r → ℂ) (x : RamanujanSelberg.G k r) : ℂ := ∫ y, A (x * y⁻¹) * φ y ∂μ

theorem Sa_meas (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) (g : RamanujanSelberg.G k r) :
    Measurable fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => RationalTranslateSum A p.1 (g * p.2⁻¹) := by
  refine Measurable.tsum fun a => ?_
  refine (hA.comp ?_).measurable
  exact ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul
    (continuous_const.mul continuous_snd.inv)

theorem G_meas (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) (g : RamanujanSelberg.G k r) :
    Measurable fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => ∑' a : RationalGeneralLinear k r, ‖A (p.1.1⁻¹ * a.1 * (g * p.2⁻¹))‖ₑ := by
  refine Measurable.ennreal_tsum fun a => ?_
  refine (hA.comp ?_).enorm.measurable
  exact ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul
    (continuous_const.mul continuous_snd.inv)

set_option synthInstance.maxHeartbeats 200000 in
theorem G_eq (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) (φ : RamanujanSelberg.G k r → ℂ) (hφ : AEMeasurable φ Z.μ)
    (g : RamanujanSelberg.G k r) :
    ∫⁻ p, (∑' a : RationalGeneralLinear k r, ‖A (p.1.1⁻¹ * a.1 * (g * p.2⁻¹))‖ₑ) * ‖φ p.2‖ₑ ∂((Z.μU.restrict Z.DU).prod Z.μ) =
      ∫⁻ y, ‖φ y‖ₑ * AbsolutePeriodIntegral Z A (g * y⁻¹) ∂Z.μ := by
  have := nu_fin Z
  have := Z.h
  have hsf : SFinite Z.μ := inferInstance
  have hm : AEMeasurable (fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => (∑' a : RationalGeneralLinear k r, ‖A (p.1.1⁻¹ * a.1 * (g * p.2⁻¹))‖ₑ) * ‖φ p.2‖ₑ)
      ((Z.μU.restrict Z.DU).prod Z.μ) := by
    have h2 : AEMeasurable (fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => ‖φ p.2‖ₑ) ((Z.μU.restrict Z.DU).prod Z.μ) := hφ.enorm.comp_snd
    exact (G_meas A hA g).aemeasurable.mul h2
  rw [lintegral_prod_symm _ hm]
  refine lintegral_congr fun y => ?_
  show ∫⁻ u in Z.DU, (∑' a : RationalGeneralLinear k r, ‖A (u.1⁻¹ * a.1 * (g * y⁻¹))‖ₑ) * ‖φ y‖ₑ ∂Z.μU = _
  rw [lintegral_mul_const' _ _ enorm_ne_top, mul_comm]
  rfl


theorem chi_enorm (Z : Fix k r) (u : RamanujanSelberg.G k r) : ‖(Z.χ u : ℂ)‖ₑ = 1 := by
  rw [← ofReal_norm_eq_enorm, ArtinGaloisProofs.SpectralMeasureMeasurability.chi_norm]; simp

set_option synthInstance.maxHeartbeats 200000 in
theorem F_int (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) (φ : RamanujanSelberg.G k r → ℂ) (hφ : Integrable φ Z.μ)
    (g : RamanujanSelberg.G k r) (hfin : ∫⁻ y, ‖φ y‖ₑ * AbsolutePeriodIntegral Z A (g * y⁻¹) ∂Z.μ ≠ ⊤) :
    Integrable (fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => RationalTranslateSum A p.1 (g * p.2⁻¹) * φ p.2 * Z.χ p.1.1)
      ((Z.μU.restrict Z.DU).prod Z.μ) := by
  have := nu_fin Z
  have := Z.h
  have hsf : SFinite Z.μ := inferInstance
  refine ⟨?_, ?_⟩
  · have h1 : AEStronglyMeasurable (fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => φ p.2) ((Z.μU.restrict Z.DU).prod Z.μ) :=
      hφ.1.comp_snd
    exact ((Sa_meas A hA g).aestronglyMeasurable.mul h1).mul
      ((ArtinGaloisProofs.SpectralMeasureMeasurability.chi_cont Z).comp continuous_fst).aestronglyMeasurable
  · show ∫⁻ p, ‖RationalTranslateSum A p.1 (g * p.2⁻¹) * φ p.2 * Z.χ p.1.1‖ₑ ∂((Z.μU.restrict Z.DU).prod Z.μ) < ⊤
    refine lt_of_le_of_lt (le_trans (lintegral_mono fun p => ?_) (le_of_eq (G_eq Z A hA φ hφ.1.aemeasurable g)))
      (lt_top_iff_ne_top.2 hfin)
    rw [enorm_mul, enorm_mul, chi_enorm, mul_one]
    exact mul_le_mul_left (enorm_tsum_le_tsum_enorm) _

set_option synthInstance.maxHeartbeats 200000 in
theorem ae_T (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) (φ : RamanujanSelberg.G k r → ℂ) (hφ : Integrable φ Z.μ)
    (g : RamanujanSelberg.G k r) (hfin : ∫⁻ y, ‖φ y‖ₑ * AbsolutePeriodIntegral Z A (g * y⁻¹) ∂Z.μ ≠ ⊤) :
    ∀ᵐ u ∂(Z.μU.restrict Z.DU), Summable (fun a : RationalGeneralLinear k r => adelicConvolution Z.μ A φ (u.1⁻¹ * a.1 * g)) ∧
      ∑' a : RationalGeneralLinear k r, adelicConvolution Z.μ A φ (u.1⁻¹ * a.1 * g) = ∫ y, RationalTranslateSum A u (g * y⁻¹) * φ y ∂Z.μ := by
  have := nu_fin Z
  have := Z.h
  have hsf : SFinite Z.μ := inferInstance
  have hm : AEMeasurable (fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => (∑' a : RationalGeneralLinear k r, ‖A (p.1.1⁻¹ * a.1 * (g * p.2⁻¹))‖ₑ) * ‖φ p.2‖ₑ)
      ((Z.μU.restrict Z.DU).prod Z.μ) := by
    have h2 : AEMeasurable (fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => ‖φ p.2‖ₑ) ((Z.μU.restrict Z.DU).prod Z.μ) :=
      hφ.1.aemeasurable.enorm.comp_snd
    exact (G_meas A hA g).aemeasurable.mul h2
  have hI : ∫⁻ u, (∫⁻ y, (∑' a : RationalGeneralLinear k r, ‖A (u.1⁻¹ * a.1 * (g * y⁻¹))‖ₑ) * ‖φ y‖ₑ ∂Z.μ) ∂(Z.μU.restrict Z.DU) ≠ ⊤ := by
    rw [← lintegral_prod _ hm, G_eq Z A hA φ hφ.1.aemeasurable g]; exact hfin
  have hae := ae_lt_top' hm.lintegral_prod_right' hI
  filter_upwards [hae] with u hu
  have hf : ∀ a : RationalGeneralLinear k r, AEStronglyMeasurable (fun y => A (u.1⁻¹ * a.1 * (g * y⁻¹)) * φ y) Z.μ := fun a =>
    (hA.comp (continuous_const.mul (continuous_const.mul continuous_inv))).aestronglyMeasurable.mul hφ.1
  have hsum : ∑' a : RationalGeneralLinear k r, ∫⁻ y, ‖A (u.1⁻¹ * a.1 * (g * y⁻¹)) * φ y‖ₑ ∂Z.μ =
      ∫⁻ y, (∑' a : RationalGeneralLinear k r, ‖A (u.1⁻¹ * a.1 * (g * y⁻¹))‖ₑ) * ‖φ y‖ₑ ∂Z.μ := by
    rw [← lintegral_tsum fun a => (hf a).enorm]
    congr 1; funext y
    simp only [enorm_mul]; rw [ENNReal.tsum_mul_right]
  have hcv : ∀ a : RationalGeneralLinear k r, adelicConvolution Z.μ A φ (u.1⁻¹ * a.1 * g) = ∫ y, A (u.1⁻¹ * a.1 * (g * y⁻¹)) * φ y ∂Z.μ := fun a => by
    simp only [adelicConvolution, mul_assoc]
  refine ⟨Summable.of_enorm ?_, ?_⟩
  · refine ne_top_of_le_ne_top (hsum ▸ hu.ne) (ENNReal.tsum_le_tsum fun a => ?_)
    rw [hcv]; exact enorm_integral_le_lintegral_enorm _
  · simp_rw [hcv]
    rw [← integral_tsum hf (hsum ▸ hu.ne)]
    congr 1; funext y
    simp only [RationalTranslateSum]; rw [tsum_mul_right]

end ArtinGaloisProofs.SlicePoincareMembership
