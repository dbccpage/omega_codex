import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.WeightedSmoothClass
import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.IntegrandDecay
import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.KernelEntries
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

section gen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_matrix_det {n : ℕ} {U : Set E} {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) U) : ContDiffOn ℝ ∞ (fun y => (M y).det) U := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffOn.sum fun τ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

theorem contDiffOn_matrix_inv_apply {n : ℕ} {U : Set E} {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) U) (hd : ∀ y ∈ U, (M y).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => (M y)⁻¹ i j) U := by
  have hdet := contDiffOn_matrix_det hM
  have hadj : ContDiffOn ℝ ∞ (fun y => (M y).adjugate i j) U := by
    simp only [Matrix.adjugate_apply]
    refine contDiffOn_matrix_det fun a b => ?_
    by_cases h : a = j
    · subst h; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne h]; exact hM a b
  have e : ∀ y, (M y)⁻¹ i j = ((M y).det)⁻¹ * (M y).adjugate i j := fun y => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; simp
  simp only [e]
  exact (hdet.inv hd).mul hadj
end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem contDiff_hm_apply (σ : X.Φ) (i j : Fin N) : ContDiff ℝ ∞ (fun y : X.H => hm (y σ) i j) := by
  have h1 : ContDiff ℝ ∞ (fun y : X.H => y σ i j) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun y : X.H => y σ j i) := by fun_prop
  have e : (fun y : X.H => hm (y σ) i j) = fun y => Complex.ofRealCLM ((y σ i j + y σ j i) / 2) +
      I * Complex.ofRealCLM ((y σ i j - y σ j i) / 2) := by
    funext y; simp [hm]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp ((h1.add h2).div_const 2)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((h1.sub h2).div_const 2)))

theorem det_ne {y : X.H} (hy : y ∈ X.cone) (σ : X.Φ) : (hm (y σ)).det ≠ 0 := (hy σ).det_pos.ne'

theorem contDiffOn_hm_inv_apply (σ : X.Φ) (i j : Fin N) : ContDiffOn ℝ ∞ (fun y : X.H => (hm (y σ))⁻¹ i j) X.cone :=
  contDiffOn_matrix_inv_apply (fun a b => (contDiff_hm_apply X σ a b).contDiffOn) (fun y hy => det_ne X hy σ) i j

theorem contDiff_det_hm (σ : X.Φ) : ContDiff ℝ ∞ (fun y : X.H => (hm (y σ)).det) := by
  rw [← contDiffOn_univ]; exact contDiffOn_matrix_det fun a b => (contDiff_hm_apply X σ a b).contDiffOn

theorem dete_eq_prod_det_re (y : X.H) : X.detProduct₂ y = ∏ σ, ((hm (y σ)).det).re := rfl

theorem contDiff_dete : ContDiff ℝ ∞ X.detProduct₂ := by
  have : X.detProduct₂ = fun y => ∏ σ, Complex.reCLM ((hm (y σ)).det) := funext fun y => by simp [dete_eq_prod_det_re]
  rw [this]
  exact contDiff_prod fun σ _ => Complex.reCLM.contDiff.comp (contDiff_det_hm X σ)

theorem contDiffOn_log_dete : ContDiffOn ℝ ∞ (fun y : X.H => ((Real.log (X.detProduct₂ y) : ℝ) : ℂ)) X.cone :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiff_dete X).contDiffOn.log
    fun y hy => (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hy).ne')

theorem tr_u (x x' : X.H) (σ : X.Φ) :
    (X.u x x' 1 σ).trace = ∑ i, ∑ l, hm (x' σ) i l * (hm (x σ))⁻¹ l i := by
  rw [ArtinGaloisProofs.GindikinIntegralSplit.u_one]; simp [Matrix.trace, Matrix.mul_apply]

def phi (s : ℂ) (y x' : X.H) : ℂ :=
  -(s * ((Real.log (X.detProduct₂ y) : ℝ) : ℂ)) - ∑ σ, ∑ i, ∑ l, hm (x' σ) i l * (hm (y σ))⁻¹ l i

theorem kc_eq_exp_mul_exp_phi (s : ℂ) {y x' : X.H} (hy : y ∈ X.cone) (hx' : x' ∈ X.cone) :
    ArtinGalois.ConeSegmentHomotopy.kc X s y x' = cexp (s * ((Real.log (X.detProduct₂ x') : ℝ) : ℂ)) * cexp (phi X s y x') := by
  have h1 := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hy
  have h2 := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx'
  unfold ArtinGalois.ConeSegmentHomotopy.kc phi
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (div_pos h2 h1).ne'), ← Complex.ofReal_log (div_pos h2 h1).le,
    Real.log_div h2.ne' h1.ne', ← Complex.exp_add, ← Complex.exp_add]
  simp only [tr_u]
  congr 1
  push_cast; ring

theorem norm_hm_apply_le (y : X.H) (σ : X.Φ) (i j : Fin N) : ‖hm (y σ) i j‖ ≤ 2 * (1 + ‖y‖) := by
  have h1 := ArtinGaloisProofs.GindikinIntegralSplit.norm_hm_entry_le_two_mul_norm (y σ) i j
  have h2 : ‖y σ‖ ≤ ‖y‖ := norm_le_pi_norm y σ
  linarith

end ArtinGaloisProofs.z6ker
