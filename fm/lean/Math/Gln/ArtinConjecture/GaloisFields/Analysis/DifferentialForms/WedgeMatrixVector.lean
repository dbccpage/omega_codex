import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.WedgeForm
import Gln.ArtinConjecture.GaloisFields.Analysis.DifferentialForms.WedgeClosed

set_option autoImplicit false
open scoped ContDiff
noncomputable section

namespace ArtinGaloisProofs.OmegaLeibnizWedge

def mvL (δ : Type) [Fintype δ] : (δ → δ → ℂ) →ₗ[ℝ] (δ → ℂ) →ₗ[ℝ] (δ → ℂ) :=
  LinearMap.mk₂ ℝ (fun M v b => ∑ b', M b b' * v b')
    (fun M M' v => by funext b; simp [add_mul, Finset.sum_add_distrib])
    (fun c M v => by funext b; simp [Finset.mul_sum, mul_assoc])
    (fun M v v' => by funext b; simp [mul_add, Finset.sum_add_distrib])
    (fun c M v => by funext b; simp [Finset.mul_sum, mul_left_comm])

def mvB (δ : Type) [Fintype δ] : (δ → δ → ℂ) →L[ℝ] (δ → ℂ) →L[ℝ] (δ → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ mvL δ)

theorem mvB_apply (δ : Type) [Fintype δ] (M : δ → δ → ℂ) (v : δ → ℂ) :
    mvB δ M v = fun b => ∑ b', M b b' * v b' := rfl

end ArtinGaloisProofs.OmegaLeibnizWedge

theorem ArtinGalois.ThetaKernelLeibniz.wedgeCl_holds : ArtinGalois.ThetaKernelLeibniz.WedgeCl := by
  unfold ArtinGalois.ThetaKernelLeibniz.WedgeCl
  intro E _ _ _ δ _ _ d q U hU T η hT hη hdT hdη
  refine ⟨fun p => ArtinGaloisProofs.OmegaLeibnizWedge.wedge (ArtinGaloisProofs.OmegaLeibnizWedge.mvB δ) (T p) (η p),
    ArtinGaloisProofs.OmegaLeibnizWedge.wedge_contDiffOn _ hT hη, fun p hp => ?_, fun p W => ?_⟩
  · have hTd : DifferentiableAt ℝ T p :=
      (hT.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hηd : DifferentiableAt ℝ η p :=
      (hη.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact ArtinGaloisProofs.OmegaLeibnizWedge.wedge_closed _ hTd hηd (hdT p hp) (hdη p hp)
  · rw [ArtinGaloisProofs.OmegaLeibnizWedge.wedge_apply,
      ← Equiv.sum_comp (Equiv.permCongr (finSumFinEquiv : Fin d ⊕ Fin q ≃ Fin (d + q)))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Equiv.permCongr_apply, Equiv.Perm.sign_permCongr, Units.smul_def,
      ArtinGaloisProofs.OmegaLeibnizWedge.mvB_apply]
    ext b
    simp

end
