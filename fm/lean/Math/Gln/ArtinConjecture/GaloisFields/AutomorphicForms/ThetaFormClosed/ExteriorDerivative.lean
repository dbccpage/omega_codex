import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormClosed.AlternatingSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizTheta
open ArtinGalois.Z ArtinGaloisProofs.ThetaSmoothness
variable {J : Type} [Fintype J] [DecidableEq J] {δ : Type} [Fintype δ]

theorem Th_fderiv (h1a : T1a) [Nonempty J] (αs : δ → δ → Frac J) (hα : ∀ b b', Good (αs b b')) (c : ℂ) {d : ℕ}
    (e : J ≃ Fin d) {H : J → J → ℂ} (hH : H ∈ Dom J) (w : Fin d → J → J → ℂ) (C : J → J → ℂ) :
    fderiv ℝ (fun G => ThetaAlternatingForm h1a αs hα c e G w) H C =
      fun b b' => c * fderiv ℂ (fun G => theta (αs b b') G (fun j => w (e j))) H C := by
  have heq : (fun G => ThetaAlternatingForm h1a αs hα c e G w) =ᶠ[𝓝 H]
      fun G b b' => c * theta (αs b b') G (fun j => w (e j)) := by
    filter_upwards [dom_open.mem_nhds hH] with G hG
    rw [Th_apply h1a αs hα c e hG]
  rw [heq.fderiv_eq]
  have hr : ∀ b b', HasFDerivAt (fun G => c * theta (αs b b') G (fun j => w (e j)))
      (c • (fderiv ℂ (fun G => theta (αs b b') G (fun j => w (e j))) H).restrictScalars ℝ) H :=
    fun b b' => ((theta_diffAt h1a (hα b b') hH _).hasFDerivAt.restrictScalars ℝ).const_mul c
  rw [fderiv_pi (fun b => differentiableAt_pi.2 fun b' => (hr b b').differentiableAt)]
  funext b
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (fun b' => (hr b b').differentiableAt)]
  funext b'
  simp only [ContinuousLinearMap.pi_apply]
  rw [(hr b b').fderiv]
  simp

theorem Th_closed (hCl : ArtinGalois.ThetaKernelLeibniz.ThCl) (h1a : T1a) (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) [Nonempty J] (αs : δ → δ → Frac J)
    (hα : ∀ b b', Good (αs b b')) (c : ℂ) {d : ℕ} (e : J ≃ Fin d) {H : J → J → ℂ} (hH : H ∈ Dom J) :
    extDeriv (ThetaAlternatingForm h1a αs hα c e) H = 0 := by
  have hdiff : DifferentiableAt ℝ (ThetaAlternatingForm h1a αs hα c e) H :=
    ((Th_smooth h1a hD αs hα c e).differentiableOn (by simp)).differentiableAt (dom_open.mem_nhds hH)
  ext v b b'
  rw [extDeriv_apply hdiff v]
  simp only [Th_fderiv h1a αs hα c e hH]
  have h := alt_sum hCl h1a (hα b b') hH e v
  simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  simp_rw [mul_left_comm _ c]
  rw [← Finset.mul_sum, h, mul_zero]

end ArtinGaloisProofs.OmegaLeibnizTheta
