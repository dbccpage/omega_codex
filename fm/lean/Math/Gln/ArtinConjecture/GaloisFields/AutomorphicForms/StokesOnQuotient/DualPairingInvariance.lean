import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem tensorRep_mul₂ (y y' : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (hy : ∀ σ, (y σ).det ≠ 0) (hy' : ∀ σ, (y' σ).det ≠ 0) :
    X.tensorRepMatrix y * X.tensorRepMatrix y' = X.tensorRepMatrix fun σ => y σ * y' σ := by
  ext a b
  have hyy : ∀ σ, (y σ * y' σ).det ≠ 0 := fun σ => by rw [det_mul]; exact mul_ne_zero (hy σ) (hy' σ)
  simp only [Setup.tensorRepMatrix, Matrix.mul_apply, Matrix.of_apply, dif_pos (hy _), dif_pos (hy' _), dif_pos (hyy _)]
  have hm : ∀ σ, GeneralLinearGroup.mkOfDetNeZero _ (hyy σ) =
      GeneralLinearGroup.mkOfDetNeZero _ (hy σ) * GeneralLinearGroup.mkOfDetNeZero _ (hy' σ) := fun σ => by
    ext : 1
    rfl
  simp only [hm, map_mul, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensorRep_one₂ : X.tensorRepMatrix (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
  ext a b
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 := by simp
  have hm : GeneralLinearGroup.mkOfDetNeZero (1 : Matrix (Fin N) (Fin N) ℂ) h1 = 1 := by
    ext : 1
    rfl
  simp only [Setup.tensorRepMatrix, Matrix.of_apply, dif_pos h1, hm, map_one, Matrix.one_apply]
  rw [Finset.prod_boole]
  congr 1
  simp [funext_iff]

theorem rho_dot (g : GL (Fin N) K) (u w : X.δ → ℂ) : (X.ρ true g *ᵥ u) ⬝ᵥ (X.ρ false g *ᵥ w) = u ⬝ᵥ w := by
  simp only [Setup.ρ, if_true, Bool.false_eq_true, if_false]
  rw [← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec, mulVec_mulVec, tensorRep_mul₂]
  · have : (fun σ : K →+* ℂ => (g⁻¹).val.map σ * g.val.map σ) = fun _ => 1 := by
      funext σ
      rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero σ) (map_one σ)]
    rw [this, tensorRep_one₂, one_mulVec]
  · intro σ
    have := RingHom.map_det σ (g⁻¹).val
    simp only [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (map_ne_zero σ).mpr ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit g⁻¹)).ne_zero
  · intro σ
    have := RingHom.map_det σ g.val
    simp only [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (map_ne_zero σ).mpr ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit g)).ne_zero

end

theorem hermitianMatrix_conjTranspose {N : ℕ} (y : Fin N → Fin N → ℝ) : (hm y)ᴴ = hm y := by
  ext a b
  simp only [hm, conjTranspose_apply, Matrix.of_apply]
  apply Complex.ext <;> simp <;> ring

theorem hermitianMatrix_hermitianCoords₃ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : Mᴴ = M) : hm (un M) = M := by
  ext a b
  have h : star (M a b) = M b a := by
    have := congr_fun (congr_fun hM b) a
    simpa [conjTranspose_apply] using this
  have hre : (M b a).re = (M a b).re := by rw [← h]; simp
  have him : (M b a).im = -(M a b).im := by rw [← h]; simp
  simp only [hm, un, Matrix.of_apply]
  apply Complex.ext <;> simp [hre, him] <;> ring

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem hermitianMatrix_act₃ (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    hm (X.act g x σ) = g.val.map σ.1 * hm (x σ) * (g.val.map σ.1)ᴴ := by
  unfold Setup.act
  apply hermitianMatrix_hermitianCoords₃
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hermitianMatrix_conjTranspose, mul_assoc]

theorem dlog_act (g : GL (Fin N) K) (x v : X.H) : X.dlog (X.act g x) (X.act g v) = X.dlog x v := by
  unfold Setup.dlog
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hermitianMatrix_act₃, hermitianMatrix_act₃]
  set G := g.val.map σ.1
  have hG : IsUnit G.det := by
    have := RingHom.map_det σ.1 g.val
    simp only [RingHom.mapMatrix_apply] at this
    rw [← this, isUnit_iff_ne_zero]
    exact (map_ne_zero σ.1).mpr ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit g)).ne_zero
  have hG' : IsUnit Gᴴ.det := by rw [det_conjTranspose]; exact hG.star
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc ((Gᴴ)⁻¹ * ((hm (x σ))⁻¹ * G⁻¹) * (G * hm (v σ) * Gᴴ)).trace
      = ((Gᴴ)⁻¹ * ((hm (x σ))⁻¹ * (G⁻¹ * G) * hm (v σ) * Gᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((hm (x σ))⁻¹ * hm (v σ) * (Gᴴ * (Gᴴ)⁻¹)).trace := by
      rw [Matrix.nonsing_inv_mul G hG, Matrix.mul_one, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = ((hm (x σ))⁻¹ * hm (v σ)).trace := by rw [Matrix.mul_nonsing_inv _ hG', Matrix.mul_one]

end
end ArtinGaloisProofs.SlabStokes
