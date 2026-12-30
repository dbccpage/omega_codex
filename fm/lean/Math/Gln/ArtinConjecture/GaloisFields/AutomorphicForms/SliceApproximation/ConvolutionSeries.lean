import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.RationalSums
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

set_option synthInstance.maxHeartbeats 200000 in
theorem series_sum_convolution_eq_sum_integral (Z : Fix k r) {m : ℕ} (A : Fin m → RamanujanSelberg.G k r → ℂ) (hA : ∀ i, Continuous (A i))
    (φ : Fin m → RamanujanSelberg.G k r → ℂ) (hφ : ∀ i, Integrable (φ i) Z.μ) (g : RamanujanSelberg.G k r)
    (hfin : ∀ i, ∫⁻ y, ‖φ i y‖ₑ * AbsolutePeriodIntegral Z (A i) (g * y⁻¹) ∂Z.μ ≠ ⊤) :
    Z.P (fun x => ∑ i, adelicConvolution Z.μ (A i) (φ i) x) g = ∑ i, ∫ y, φ i y * Z.P (A i) (g * y⁻¹) ∂Z.μ := by
  have := nu_fin Z
  have := Z.h
  have hsf : SFinite Z.μ := inferInstance
  have key : ∀ᵐ u ∂(Z.μU.restrict Z.DU), (∑' a : RationalGeneralLinear k r, ∑ i, adelicConvolution Z.μ (A i) (φ i) (u.1⁻¹ * a.1 * g)) * Z.χ u.1 =
      ∑ i, (∫ y, RationalTranslateSum (A i) u (g * y⁻¹) * φ i y ∂Z.μ) * Z.χ u.1 := by
    filter_upwards [ae_all_iff.2 fun i => ae_T Z (A i) (hA i) (φ i) (hφ i) g (hfin i)] with u hu
    rw [Summable.tsum_finsetSum (fun i _ => (hu i).1), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [(hu i).2]
  show ∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, ∑ i, adelicConvolution Z.μ (A i) (φ i) (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU = _
  rw [integral_congr_ae key, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hI := F_int Z (A i) (hA i) (φ i) (hφ i) g (hfin i)
    calc ∫ u, (∫ y, RationalTranslateSum (A i) u (g * y⁻¹) * φ i y ∂Z.μ) * Z.χ u.1 ∂(Z.μU.restrict Z.DU)
        = ∫ u, ∫ y, RationalTranslateSum (A i) u (g * y⁻¹) * φ i y * Z.χ u.1 ∂Z.μ ∂(Z.μU.restrict Z.DU) := by
          congr 1; funext u; rw [integral_mul_const]
      _ = ∫ y, ∫ u, RationalTranslateSum (A i) u (g * y⁻¹) * φ i y * Z.χ u.1 ∂(Z.μU.restrict Z.DU) ∂Z.μ :=
          integral_integral_swap hI
      _ = ∫ y, φ i y * Z.P (A i) (g * y⁻¹) ∂Z.μ := by
          congr 1; funext y
          show _ = φ i y * ∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, A i (u.1⁻¹ * a.1 * (g * y⁻¹))) * Z.χ u.1 ∂Z.μU
          rw [← integral_const_mul (φ i y)]
          congr 1; funext u
          simp only [RationalTranslateSum]; ring
  · intro i _
    refine (F_int Z (A i) (hA i) (φ i) (hφ i) g (hfin i)).integral_prod_left.congr
      (Filter.Eventually.of_forall fun u => ?_)
    exact integral_mul_const (Z.χ u.1) (fun y => RationalTranslateSum (A i) u (g * y⁻¹) * φ i y)

theorem P_le (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (x : RamanujanSelberg.G k r) : ‖Z.P A x‖ₑ ≤ AbsolutePeriodIntegral Z A x := by
  refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun u => ?_)
  rw [enorm_mul, chi_enorm, mul_one]
  exact enorm_tsum_le_tsum_enorm

set_option synthInstance.maxHeartbeats 200000 in
theorem P_meas (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) : StronglyMeasurable (Z.P A) := by
  have := nu_fin Z
  have : SFinite (Z.μU.restrict Z.DU) := inferInstance
  have h1 : Measurable fun p : RamanujanSelberg.G k r × AdelicUpperUnipotent k r => RationalTranslateSum A p.2 p.1 := by
    refine Measurable.tsum fun a => ?_
    refine (hA.comp ?_).measurable
    exact ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_const).mul continuous_fst
  have h2 : Measurable fun p : RamanujanSelberg.G k r × AdelicUpperUnipotent k r => (Z.χ p.2.1 : ℂ) :=
    ((ArtinGaloisProofs.SpectralMeasureMeasurability.chi_cont Z).comp continuous_snd).measurable
  exact StronglyMeasurable.integral_prod_right (f := fun x u => RationalTranslateSum A u x * Z.χ u.1)
    (h1.mul h2).stronglyMeasurable

end ArtinGaloisProofs.SlicePoincareMembership
