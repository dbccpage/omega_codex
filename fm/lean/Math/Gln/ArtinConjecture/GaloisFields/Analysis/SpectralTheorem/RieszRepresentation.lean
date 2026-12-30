import Gln.ArtinConjecture.GaloisFields.Analysis.SpectralTheorem.CoordinateFunctions
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex WeakDual
open scoped InnerProductSpace ComplexConjugate CompactlySupported
noncomputable section
namespace ArtinGaloisProofs.CommutingSpectralTheorem

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inner_real (X : H →L[ℂ] H) (hX : star X = X) (w : H) :
    ((⟪w, X w⟫_ℂ).re : ℂ) = ⟪w, X w⟫_ℂ := by
  apply Complex.conj_eq_iff_re.1
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hX]

variable {A : Type} [CommCStarAlgebra A]

def ofR {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

theorem star_ofReal_continuousMap {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) : star (ofR f) = ofR f := by
  ext x; simp [ofR]

def lam (k : C(characterSpace ℂ A, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (w : H) :
    C_c(characterSpace ℂ A, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (⟪w, k (ofR (f : C(characterSpace ℂ A, ℝ))) w⟫_ℂ).re
      map_add' := fun f g => by
        have : ofR ((f + g : C_c(characterSpace ℂ A, ℝ)) : C(characterSpace ℂ A, ℝ)) =
            ofR (f : C(characterSpace ℂ A, ℝ)) + ofR (g : C(characterSpace ℂ A, ℝ)) := by
          ext x; simp [ofR]
        rw [this, map_add, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun c f => by
        have : ofR ((c • f : C_c(characterSpace ℂ A, ℝ)) : C(characterSpace ℂ A, ℝ)) =
            (c : ℂ) • ofR (f : C(characterSpace ℂ A, ℝ)) := by
          ext x; simp [ofR]
        rw [this, map_smul, ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
        rfl }
    (fun f hf => by
      let h : C(characterSpace ℂ A, ℂ) :=
        ⟨fun x => (Real.sqrt (f x) : ℂ), Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
      have e : ofR (f : C(characterSpace ℂ A, ℝ)) = star h * h := by
        ext x
        have h0 : 0 ≤ f x := hf x
        simp only [ofR, ContinuousMap.coe_mk, ContinuousMap.mul_apply, ContinuousMap.star_apply, h,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
      show 0 ≤ (⟪w, k (ofR (f : C(characterSpace ℂ A, ℝ))) w⟫_ℂ).re
      rw [e, map_mul, map_star, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_nonneg (𝕜 := ℂ))


theorem rieszG (k : C(characterSpace ℂ A, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
    [MeasurableSpace (characterSpace ℂ A)] [BorelSpace (characterSpace ℂ A)] :
    ∃ ν : H → Measure (characterSpace ℂ A), (∀ w, IsFiniteMeasure (ν w)) ∧
      ∀ (u : C(characterSpace ℂ A, ℂ)) w, ∫ x, u x ∂ν w = ⟪w, k u w⟫_ℂ := by
  refine ⟨fun w => RealRMK.rieszMeasure (lam k w), fun w => inferInstance, fun u w => ?_⟩
  have hreal : ∀ f : C(characterSpace ℂ A, ℝ),
      ∫ x, f x ∂RealRMK.rieszMeasure (lam k w) = (⟪w, k (ofR f) w⟫_ℂ).re := by
    intro f
    exact RealRMK.integral_rieszMeasure (lam k w) (CompactlySupportedContinuousMap.continuousMapEquiv f)
  let ur : C(characterSpace ℂ A, ℝ) := ⟨fun x => (u x).re, Complex.continuous_re.comp u.continuous⟩
  let ui : C(characterSpace ℂ A, ℝ) := ⟨fun x => (u x).im, Complex.continuous_im.comp u.continuous⟩
  have hu : u = ofR ur + I • ofR ui := by
    ext x; simp only [ofR, ur, ui, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
      smul_eq_mul]
    rw [mul_comm]; exact (Complex.re_add_im (u x)).symm
  have hint : Integrable (fun x => u x) (RealRMK.rieszMeasure (lam k w)) :=
    Integrable.of_bound u.continuous.aestronglyMeasurable ‖u‖
      (Filter.Eventually.of_forall fun x => u.norm_coe_le_norm x)
  rw [← integral_re_add_im hint]
  have e1 : ∫ x, RCLike.re (u x) ∂RealRMK.rieszMeasure (lam k w) = ∫ x, ur x ∂RealRMK.rieszMeasure (lam k w) := rfl
  have e2 : ∫ x, RCLike.im (u x) ∂RealRMK.rieszMeasure (lam k w) = ∫ x, ui x ∂RealRMK.rieszMeasure (lam k w) := rfl
  rw [e1, e2, hreal, hreal]
  show (((⟪w, k (ofR ur) w⟫_ℂ).re : ℝ) : ℂ) + (((⟪w, k (ofR ui) w⟫_ℂ).re : ℝ) : ℂ) * I = ⟪w, k u w⟫_ℂ
  rw [inner_real _ (by rw [← map_star, star_ofReal_continuousMap]) w, inner_real _ (by rw [← map_star, star_ofReal_continuousMap]) w]
  conv_rhs => rw [hu]
  rw [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    inner_smul_right]
  ring

end ArtinGaloisProofs.CommutingSpectralTheorem
