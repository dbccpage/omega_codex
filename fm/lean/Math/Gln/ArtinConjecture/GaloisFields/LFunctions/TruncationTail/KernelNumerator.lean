import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

def KernelEntireNumerator (α : ℂ) : ℂ := -hat ArtinGaloisProofs.A6Cut.e₁ α

theorem differentiable_Gk : Differentiable ℂ KernelEntireNumerator :=
  (ArtinGaloisProofs.A6Cut.hat_diff ArtinGaloisProofs.A6Cut.e₁_smooth.continuous ArtinGaloisProofs.A6Cut.e₁_supp).neg

theorem Gk_zero_eq_one : KernelEntireNumerator 0 = 1 := ArtinGaloisProofs.A6Cut.hat_e₁_zero

theorem kk_eq_Gk_div {α : ℂ} (h : 0 < α.re) : kk α = KernelEntireNumerator α / α := ArtinGaloisProofs.A6Cut.kk_eq_neg_hat_div h

theorem exists_norm_Gk_le_on_strip (b : ℝ) : ∃ K, 0 ≤ K ∧ ∀ α : ℂ, |α.re| ≤ b → ‖KernelEntireNumerator α‖ ≤ K * (1 + α.im ^ 2)⁻¹ := by
  obtain ⟨K, hK⟩ := ArtinGaloisProofs.A6Cut.decay' ArtinGaloisProofs.A6Cut.e₁_smooth ArtinGaloisProofs.A6Cut.e₁_supp 2 b
  refine ⟨max K 0, le_max_right _ _, fun α hα => ?_⟩
  have h1 := hK α hα
  rw [KernelEntireNumerator, norm_neg]
  have hp : 0 < 1 + ‖α‖ := by positivity
  have e : (1 + ‖α‖) ^ (-((2 : ℕ) : ℝ)) = ((1 + ‖α‖) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hp.le]; norm_cast
  rw [e] at h1
  have him : |α.im| ≤ ‖α‖ := Complex.abs_im_le_norm α
  have hsq : 1 + α.im ^ 2 ≤ (1 + ‖α‖) ^ 2 := by
    have : α.im ^ 2 ≤ ‖α‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith [norm_nonneg α]
  calc ‖hat ArtinGaloisProofs.A6Cut.e₁ α‖ ≤ K * ((1 + ‖α‖) ^ 2)⁻¹ := h1
    _ ≤ max K 0 * ((1 + ‖α‖) ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
    _ ≤ max K 0 * (1 + α.im ^ 2)⁻¹ := by
        gcongr

variable {B : Base}

theorem D_gen {U : Set ℂ} (hU : IsOpen U) (A C : ℂ → B.P → ℂ)
    (hd : ∀ p, DifferentiableOn ℂ (fun w => A w p * C w (bar p)) U) (u : B.P → ℝ) (hu : Summable u)
    (hb : ∀ p, ∀ w ∈ U, ‖A w p‖ * ‖C w (bar p)‖ ≤ u p) :
    DifferentiableOn ℂ (fun w => D (A w) (C w)) U ∧ ∀ w ∈ U, ‖D (A w) (C w)‖ ≤ Real.exp (∑' p, u p) := by
  have hb' : ∀ p, ∀ w ∈ U, ‖A w p * C w (bar p)‖ ≤ u p := fun p w hw => (norm_mul_le _ _).trans (hb p w hw)
  refine ⟨?_, fun w hw => ?_⟩
  · unfold D pr
    exact (differentiableOn_tsum_of_summable_norm hu hd hU hb').cexp
  · unfold D pr
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    have hs : Summable fun p => ‖A w p * C w (bar p)‖ := hu.of_nonneg_of_le (fun p => norm_nonneg _) fun p => hb' p w hw
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun p => hb' p w hw) hu)

theorem D_cont {Z : Type} [TopologicalSpace Z] {U : Set Z} (A C : Z → B.P → ℂ)
    (hd : ∀ p, ContinuousOn (fun w => A w p * C w (bar p)) U) (u : B.P → ℝ) (hu : Summable u)
    (hb : ∀ p, ∀ w ∈ U, ‖A w p‖ * ‖C w (bar p)‖ ≤ u p) :
    ContinuousOn (fun w => D (A w) (C w)) U := by
  have hb' : ∀ p, ∀ w ∈ U, ‖A w p * C w (bar p)‖ ≤ u p := fun p w hw => (norm_mul_le _ _).trans (hb p w hw)
  unfold D pr
  exact (continuousOn_tsum hd hu hb').cexp

theorem norm_primeNorm_cpow_neg (p : B.P) (hp : 1 ≤ (nm p : ℝ)) (w : ℂ) : ‖((nm p : ℕ) : ℂ) ^ (-w)‖ = (nm p : ℝ) ^ (-w.re) := by
  have h0 : (0 : ℝ) < nm p := by linarith
  have := Complex.norm_cpow_eq_rpow_re_of_pos h0 (-w)
  simpa using this

theorem sh_norm (a : B.P → ℂ) (w : ℂ) (p : B.P) (hp : 1 ≤ (nm p : ℝ)) : ‖sh a w p‖ = ‖a p‖ * (nm p : ℝ) ^ (-w.re) := by
  rw [sh, norm_mul, norm_primeNorm_cpow_neg p hp]

theorem sh_sh (a : B.P → ℂ) (u w : ℂ) (hp : ∀ p : B.P, 1 ≤ (nm p : ℝ)) : sh (sh a u) w = sh a (u + w) := by
  funext p
  have h0 : ((nm p : ℕ) : ℂ) ≠ 0 := by
    have := hp p; norm_cast; intro h; rw [h] at this; norm_num at this
  simp only [sh, mul_assoc]
  rw [← cpow_add _ _ h0, neg_add]

theorem sh_zero (a : B.P → ℂ) : sh a 0 = a := by
  funext p; simp [sh]

end ArtinGaloisProofs.MeanTailBound
