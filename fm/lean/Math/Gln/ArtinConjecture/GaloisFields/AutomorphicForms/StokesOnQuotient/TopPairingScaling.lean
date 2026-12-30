import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix Complex
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

theorem hermitianMatrix_smul₄ {N : ℕ} (r : ℝ) (y : Fin N → Fin N → ℝ) : hm (r • y) = (r : ℂ) • hm y := by
  ext a b
  simp only [hm, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  push_cast
  ring

theorem inv_smul_of_ne {N : ℕ} {c : ℂ} (hc : c ≠ 0) (A : Matrix (Fin N) (Fin N) ℂ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · have := Matrix.inv_smul' (A := A) (k := Units.mk0 c hc) h
    simpa [Units.smul_def] using this
  · have h2 : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul]
      simpa [isUnit_iff_ne_zero, hc] using h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h2, smul_zero]

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem dlog_smul {r : ℝ} (hr : 0 < r) (x v : X.H) : X.dlog (r • x) v = (r : ℂ)⁻¹ * X.dlog x v := by
  unfold Setup.dlog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Pi.smul_apply, hermitianMatrix_smul₄, inv_smul_of_ne (ofReal_ne_zero.mpr hr.ne'), Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

theorem alt_scale {n : ℕ} {r : ℝ} (hr : 0 < r) (f f' : X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ))
    (h : ∀ v, f' (r • v) = f v) (v : Fin n → X.H) : f' v = ((r⁻¹) ^ n : ℝ) • f v := by
  have e : v = r • (r⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  calc f' v = f' (r • (r⁻¹ • v)) := by rw [← e]
    _ = f (fun i => r⁻¹ • v i) := h _
    _ = ((r⁻¹) ^ n : ℝ) • f v := by
      rw [f.map_smul_univ (fun _ => r⁻¹) v, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem top_scale {r : ℝ} (hr : 0 < r) (x : X.H) (α α' : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β β' : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (hα : ∀ v, α' (r • v) = α v) (hβ : ∀ v, β' (r • v) = β v) :
    X.top (r • x) α' β' = (((r ^ (1 + X.q' + X.q))⁻¹ : ℝ) : ℂ) * X.top x α β := by
  unfold Setup.top
  simp only [dlog_smul X hr, alt_scale X hr α α' hα, alt_scale X hr β β' hβ, smul_dotProduct, dotProduct_smul,
    Complex.real_smul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  push_cast
  simp only [inv_pow, pow_add, pow_one]
  have : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  field_simp

end
end ArtinGaloisProofs.SlabStokes
