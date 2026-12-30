import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RealOrComplex

open Filter Complex MeasureTheory Set
open scoped Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixDerivatives
open GeneralLinearForms.ArchimedeanWhittaker

section cal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (v : E) (Φ : E → ℂ) (x : E) : ℂ := fderiv ℝ Φ x v

variable {U : Set E} (hU : IsOpen U) {Φ Ψ : E → ℂ} (h : ContDiffOn ℝ ∞ Φ U) (h' : ContDiffOn ℝ ∞ Ψ U)
include hU h

theorem contDiffOn_fderiv_smooth : ContDiffOn ℝ ∞ (fderiv ℝ Φ) U := h.fderiv_of_isOpen hU (by simp)

theorem contDiffOn_dirDeriv (v : E) : ContDiffOn ℝ ∞ (D v Φ) U := (contDiffOn_fderiv_smooth hU h).clm_apply contDiffOn_const

theorem dat {x : E} (hx : x ∈ U) : DifferentiableAt ℝ Φ x :=
  (h.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

theorem D_comm (v w : E) {x : E} (hx : x ∈ U) : D v (D w Φ) x = D w (D v Φ) x := by
  have hc : ContDiffAt ℝ ∞ Φ x := h.contDiffAt (hU.mem_nhds hx)
  have hs := hc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    ((contDiffOn_fderiv_smooth hU h).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have key : ∀ v w : E, D v (D w Φ) x = fderiv ℝ (fderiv ℝ Φ) x v w := by
    intro v w
    show fderiv ℝ (fun y => fderiv ℝ Φ y w) x v = _
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [key, key]; exact hs v w

omit h in
theorem D_congr (he : ∀ x ∈ U, Φ x = Ψ x) (v : E) {x : E} (hx : x ∈ U) : D v Φ x = D v Ψ x := by
  have : Φ =ᶠ[𝓝 x] Ψ := Filter.eventually_of_mem (hU.mem_nhds hx) he
  rw [D, D, this.fderiv_eq]

include h'
theorem D_mul (v : E) {x : E} (hx : x ∈ U) : D v (fun y => Φ y * Ψ y) x = D v Φ x * Ψ x + Φ x * D v Ψ x := by
  unfold D
  rw [fderiv_fun_mul (dat hU h hx) (dat hU h' hx)]
  simp; ring

theorem D_add (v : E) {x : E} (hx : x ∈ U) : D v (fun y => Φ y + Ψ y) x = D v Φ x + D v Ψ x := by
  unfold D
  rw [fderiv_fun_add (dat hU h hx) (dat hU h' hx)]
  simp

theorem D_lin (c : ℂ) (v : E) {x : E} (hx : x ∈ U) :
    D v (fun y => (Φ y - I * Ψ y) / c) x = (D v Φ x - I * D v Ψ x) / c := by
  unfold D
  have e : (fun y => (Φ y - I * Ψ y) / c) = fun y => c⁻¹ * Φ y + (-(c⁻¹ * I)) * Ψ y := by
    ext y; rw [div_eq_mul_inv]; ring
  rw [e, fderiv_fun_add ((dat hU h hx).const_mul _) ((dat hU h' hx).const_mul _),
    fderiv_const_mul (dat hU h hx), fderiv_const_mul (dat hU h' hx)]
  simp [div_eq_mul_inv]; ring

end cal

section rc
variable {𝕜 : Type} [RCLike 𝕜]

theorem im0 (h : (RCLike.I : 𝕜) = 0) (x : 𝕜) : RCLike.im x = 0 := by
  rw [← RCLike.re_add_im x, h]; simp

theorem realDegree_eq_one_add_im_I : (dd 𝕜 : ℂ) = 1 + (RCLike.im (RCLike.I : 𝕜) : ℝ) := by
  rcases (GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp
  · rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
    · obtain ⟨x, hx⟩ := h2.2 Complex.I
      rw [cc, im0 h x] at hx
      have := congrArg Complex.im hx
      simp at this
    · rw [h1, h]; norm_num

theorem realDegree_ne_zero : (dd 𝕜 : ℂ) ≠ 0 := by
  have : 0 < dd 𝕜 := Module.finrank_pos
  exact_mod_cast this.ne'

theorem hol (l : 𝕜 →ₗ[ℝ] ℂ) (z : 𝕜) :
    l z - I * l (z * RCLike.I) = cc z * (l 1 - I * l RCLike.I) := by
  have e1 : z = RCLike.re z • (1 : 𝕜) + RCLike.im z • (RCLike.I : 𝕜) := by
    conv_lhs => rw [← RCLike.re_add_im z]
    simp [RCLike.real_smul_eq_coe_mul]
  rcases RCLike.I_mul_I (K := 𝕜) with h | h
  · have h0 := im0 h z
    rw [h0] at e1
    rw [cc, h0, h, mul_zero, map_zero]
    conv_lhs => rw [e1]
    simp
  · have e2 : z * RCLike.I = RCLike.re z • (RCLike.I : 𝕜) + (-RCLike.im z) • (1 : 𝕜) := by
      conv_lhs => rw [e1]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, h, one_mul]; simp
    have a : l z = RCLike.re z * l 1 + RCLike.im z * l RCLike.I := by
      conv_lhs => rw [e1]
      simp
    have b : l (z * RCLike.I) = RCLike.re z * l RCLike.I - RCLike.im z * l 1 := by
      rw [e2]; simp; ring
    rw [a, b, cc]
    linear_combination ((RCLike.im z : ℂ) * l RCLike.I) * I_sq
end rc

end GeneralLinearForms.Proofs₂.MatrixDerivatives
