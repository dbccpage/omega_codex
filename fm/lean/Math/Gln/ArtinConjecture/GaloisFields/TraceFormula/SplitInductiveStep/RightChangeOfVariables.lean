import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.AveragedTestFunctions
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive

variable {x : LocalCorrespondence.LF} {r : ℕ}

abbrev muP (D : LocalCorrespondence.Ms x) (r : ℕ) : Measure ((Fin r → x.K) × (Fin r → x.K)) :=
  (Measure.pi fun _ : Fin r => D.dx).prod (Measure.pi fun _ : Fin r => D.dx)

theorem pair_vecMul (D : LocalCorrespondence.Ms x) (a b : x.G r) (f : (Fin r → x.K) × (Fin r → x.K) → ℂ) :
    ∫ z, f (z.1 ᵥ* a.val, z.2 ᵥ* b.val) ∂muP D r =
      ((‖a.val.det‖⁻¹ * ‖b.val.det‖⁻¹ : ℝ) : ℂ) * ∫ z, f z ∂muP D r := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let e : ((Fin r → x.K) × (Fin r → x.K)) ≃ᵐ ((Fin r → x.K) × (Fin r → x.K)) :=
    MeasurableEquiv.prodCongr (SymplecticTransfer.vecMulH a).toMeasurableEquiv (SymplecticTransfer.vecMulH b).toMeasurableEquiv
  have hm : (muP D r).map e = (ENNReal.ofReal ‖a.val.det‖⁻¹ • Measure.pi fun _ : Fin r => D.dx).prod
      (ENNReal.ofReal ‖b.val.det‖⁻¹ • Measure.pi fun _ : Fin r => D.dx) := by
    rw [← SymplecticTransfer.vec_map_vecMul, ← SymplecticTransfer.vec_map_vecMul]
    exact (Measure.map_prod_map _ _ (SymplecticTransfer.vecMulH a).toMeasurableEquiv.measurable
      (SymplecticTransfer.vecMulH b).toMeasurableEquiv.measurable).symm
  have h1 : ∫ z, f (z.1 ᵥ* a.val, z.2 ᵥ* b.val) ∂muP D r = ∫ z, f z ∂((muP D r).map e) :=
    (integral_map_equiv e f).symm
  rw [h1, hm, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, integral_smul_measure]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [Complex.real_smul]

def trG (a : x.G r) : x.G r :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero a.valᵀ (by rw [det_transpose]; exact Matrix.GeneralLinearGroup.det_ne_zero a)

theorem pair_mulVec (D : LocalCorrespondence.Ms x) (a b : x.G r) (f : (Fin r → x.K) × (Fin r → x.K) → ℂ) :
    ∫ z, f (a.val *ᵥ z.1, b.val *ᵥ z.2) ∂muP D r =
      ((‖a.val.det‖⁻¹ * ‖b.val.det‖⁻¹ : ℝ) : ℂ) * ∫ z, f z ∂muP D r := by
  have h := pair_vecMul D (trG a) (trG b) f
  have ea : (trG a).val = a.valᵀ := rfl
  have eb : (trG b).val = b.valᵀ := rfl
  simp only [ea, eb, vecMul_transpose, det_transpose] at h
  exact h

theorem z_subst (D : LocalCorrespondence.Ms x) (a b : x.G r) (η : (Fin r → x.K) × (Fin r → x.K) → ℂ)
    (F : (Fin r → x.K) × (Fin r → x.K) → ℂ) :
    ∫ z, (∫ w, η w * (D.ψ (-(∑ i, w.1 i * z.1 i) + ∑ i, w.2 i * z.2 i) : ℂ) ∂muP D r) *
        F (a.val *ᵥ z.1, b.val *ᵥ z.2) ∂muP D r =
      ∫ ζ, (∫ y, η (y.1 ᵥ* a.val, y.2 ᵥ* b.val) * (D.ψ (-(∑ i, y.1 i * ζ.1 i) + ∑ i, y.2 i * ζ.2 i) : ℂ) ∂muP D r) *
        F ζ ∂muP D r := by
  have da : ‖a.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero a)
  have db : ‖b.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero b)
  have inner : ∀ z : (Fin r → x.K) × (Fin r → x.K),
      (∫ w, η w * (D.ψ (-(∑ i, w.1 i * z.1 i) + ∑ i, w.2 i * z.2 i) : ℂ) ∂muP D r) =
        ((‖a.val.det‖ * ‖b.val.det‖ : ℝ) : ℂ) * ∫ y, η (y.1 ᵥ* a.val, y.2 ᵥ* b.val) *
          (D.ψ (-(∑ i, y.1 i * (a.val *ᵥ z.1) i) + ∑ i, y.2 i * (b.val *ᵥ z.2) i) : ℂ) ∂muP D r := fun z => by
    have h := pair_vecMul D a b fun w => η w * (D.ψ (-(∑ i, w.1 i * z.1 i) + ∑ i, w.2 i * z.2 i) : ℂ)
    have e : ∀ y : (Fin r → x.K) × (Fin r → x.K),
        (∑ i, (y.1 ᵥ* a.val) i * z.1 i) = ∑ i, y.1 i * (a.val *ᵥ z.1) i ∧
        (∑ i, (y.2 ᵥ* b.val) i * z.2 i) = ∑ i, y.2 i * (b.val *ᵥ z.2) i := fun y =>
      ⟨(dotProduct_mulVec y.1 a.val z.1).symm, (dotProduct_mulVec y.2 b.val z.2).symm⟩
    simp only [(e _).1, (e _).2] at h
    rw [h, ← mul_assoc, ← Complex.ofReal_mul]
    have : ‖a.val.det‖ * ‖b.val.det‖ * (‖a.val.det‖⁻¹ * ‖b.val.det‖⁻¹) = 1 := by field_simp
    rw [this, Complex.ofReal_one, one_mul]
  simp only [inner, mul_assoc]
  rw [integral_const_mul]
  have h := pair_mulVec D a b fun ζ => (∫ y, η (y.1 ᵥ* a.val, y.2 ᵥ* b.val) *
    (D.ψ (-(∑ i, y.1 i * ζ.1 i) + ∑ i, y.2 i * ζ.2 i) : ℂ) ∂muP D r) * F ζ
  rw [h, ← mul_assoc, ← Complex.ofReal_mul]
  have : ‖a.val.det‖ * ‖b.val.det‖ * (‖a.val.det‖⁻¹ * ‖b.val.det‖⁻¹) = 1 := by field_simp
  rw [this, Complex.ofReal_one, one_mul]

end ArtinGaloisProofs.SplitOrbitStepPositive
