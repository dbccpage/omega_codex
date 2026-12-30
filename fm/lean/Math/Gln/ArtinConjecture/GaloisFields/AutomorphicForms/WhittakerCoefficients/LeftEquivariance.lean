import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.UnipotentTranslate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocalEmbedding
set_option autoImplicit false
open NumberField MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.OnePlaceWhittakerTranslate
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem whittakerCoefficient_comp_mul_right (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (h g : RamanujanSelberg.G k r) :
    Z.WhittakerCoefficientAt (fun x => f (x * h)) g = Z.WhittakerCoefficientAt f (g * h) := by
  unfold Fix.WhittakerCoefficientAt; simp only [mul_assoc]

theorem integrableOn_whittakerIntegrand₃ (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (hc : Continuous f) (hinv : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g)
    (g : RamanujanSelberg.G k r) : IntegrableOn (fun v : AdelicUpperUnipotent k r => f (v.1 * g) * (Z.χ v.1 : ℂ)⁻¹) Z.DU Z.μU := by
  obtain ⟨C, hC⟩ := ArtinGaloisProofs.SpectralMeasureMeasurability.exists_bound_on_adelicUnipotent (fun x => f (x * g)) (hc.comp (continuous_id.mul continuous_const))
    (fun a x => by simp only [mul_assoc]; exact hinv a _)
  refine Measure.integrableOn_of_bounded (M := C) (by rw [Z.one]; exact ENNReal.one_ne_top) ?_ ?_
  · refine (Continuous.mul (hc.comp (continuous_subtype_val.mul continuous_const)) ?_).aestronglyMeasurable
    exact (ArtinGaloisProofs.SpectralMeasureMeasurability.chi_cont Z).inv₀ fun v => by
      intro h; have := ArtinGaloisProofs.SpectralMeasureMeasurability.chi_norm Z v.1; rw [h, norm_zero] at this; exact zero_ne_one this
  · refine Filter.Eventually.of_forall fun v => ?_
    rw [norm_mul, norm_inv, ArtinGaloisProofs.SpectralMeasureMeasurability.chi_norm Z v.1, inv_one, mul_one]
    exact hC v

theorem whittakerCoefficient_add (Z : Fix k r) (f₁ f₂ : RamanujanSelberg.G k r → ℂ) (hc₁ : Continuous f₁) (hi₁ : ∀ (a : RationalGeneralLinear k r) g, f₁ (a.1 * g) = f₁ g)
    (hc₂ : Continuous f₂) (hi₂ : ∀ (a : RationalGeneralLinear k r) g, f₂ (a.1 * g) = f₂ g) (g : RamanujanSelberg.G k r) :
    Z.WhittakerCoefficientAt (f₁ + f₂) g = Z.WhittakerCoefficientAt f₁ g + Z.WhittakerCoefficientAt f₂ g := by
  unfold Fix.WhittakerCoefficientAt
  simp only [Pi.add_apply, add_mul]
  exact integral_add (integrableOn_whittakerIntegrand₃ Z f₁ hc₁ hi₁ g) (integrableOn_whittakerIntegrand₃ Z f₂ hc₂ hi₂ g)

theorem whittakerCoefficient_smul (Z : Fix k r) (c : ℂ) (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : Z.WhittakerCoefficientAt (c • f) g = c * Z.WhittakerCoefficientAt f g := by
  unfold Fix.WhittakerCoefficientAt
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem whittakerCoefficient_sum (Z : Fix k r) {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → RamanujanSelberg.G k r → ℂ)
    (hc : ∀ i, Continuous (f i)) (hi : ∀ i (a : RationalGeneralLinear k r) g, f i (a.1 * g) = f i g) (g : RamanujanSelberg.G k r) :
    Z.WhittakerCoefficientAt (fun x => ∑ i ∈ s, c i * f i x) g = ∑ i ∈ s, c i * Z.WhittakerCoefficientAt (f i) g := by
  unfold Fix.WhittakerCoefficientAt
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul (c i) _
  · intro i _
    exact (integrableOn_whittakerIntegrand₃ Z (f i) (hc i) (hi i) g).const_mul (c i)

theorem whittakerCoefficient_unipotent_mul (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (hinv : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g) (u : RamanujanSelberg.G k r)
    (hu : u ∈ AdelicUpperUnipotent k r) (g : RamanujanSelberg.G k r) : Z.WhittakerCoefficientAt f (u * g) = Z.χ u * Z.WhittakerCoefficientAt f g := by
  have h := ArtinGaloisProofs.HeckeRightEquivariance.whittakerCoefficient_rightTranslate_unipotent Z (fun x => f (x * g)) (fun a x => by simp only [mul_assoc]; exact hinv a _) u hu
  have e1 : Z.WhittakerCoefficientAt (fun x => (fun x => f (x * g)) (x * u)) 1 = Z.WhittakerCoefficientAt f (u * g) := by
    simp only [mul_assoc]; rw [whittakerCoefficient_comp_mul_right]; simp
  rw [e1, whittakerCoefficient_comp_mul_right, one_mul] at h
  exact h

end ArtinGaloisProofs.OnePlaceWhittakerTranslate
