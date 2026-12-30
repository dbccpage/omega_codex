import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.WedgeForm
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.TermDerivative
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizTheta
open ArtinGalois.Z ArtinGaloisProofs.ThetaSmoothness
variable {J : Type} [Fintype J] [DecidableEq J]

theorem theta_diffAt (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {H : J → J → ℂ} (hH : H ∈ Dom J)
    (Mt : J → J → J → ℂ) : DifferentiableAt ℂ (fun G => theta α G Mt) H := by
  have hin : (H, Mt) ∈ Dom J ×ˢ (univ : Set (J → J → J → ℂ)) := ⟨hH, mem_univ _⟩
  have hd : DifferentiableAt ℂ (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2) (H, Mt) :=
    (h1a J α hα).1.differentiableAt ((dom_open.prod isOpen_univ).mem_nhds hin)
  have h1 : DifferentiableAt ℂ (fun G : J → J → ℂ => (G, Mt)) H := by fun_prop
  exact hd.comp H h1

theorem R_row_self (l : J → ℂ) (Mt : J → J → J → ℂ) (j : J) :
    (R l Mt).updateRow j (Matrix.of (Mt j) *ᵥ star l) = R l Mt := by
  exact updateRow_eq_self (R l Mt) j

theorem fd_hasSum (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {H : J → J → ℂ} (hH : H ∈ Dom J)
    (Mt : J → J → J → ℂ) (P1 : J → J → ℂ) (j0 : J) :
    HasSum (fun l => fderiv ℂ (g α l) (Matrix.of H *ᵥ star l) (Matrix.of P1 *ᵥ star l) * (R l Mt).det)
      (fderiv ℂ (fun G => theta α G Mt) H P1) := by
  have key := tw h1a hα j0 hH P1 Mt (Mt j0) 0
  have e1 : (fun z : ℂ => theta α (H + z • P1) (Function.update Mt j0 (Mt j0 + z • 0))) =
      (fun G => theta α G Mt) ∘ fun z : ℂ => H + z • P1 := by
    funext z; simp [Function.update_eq_self]
  have hl : HasDerivAt (fun z : ℂ => H + z • P1) P1 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const P1).const_add H
  have hd := theta_diffAt h1a hα hH Mt
  have hd' : HasFDerivAt (fun G => theta α G Mt) (fderiv ℂ (fun G => theta α G Mt) H) (H + (0 : ℂ) • P1) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  have h2 := hd'.comp_hasDerivAt (0 : ℂ) hl
  rw [e1, h2.deriv] at key
  refine key.congr_fun fun l => ?_
  have h0 : Matrix.of (0 : J → J → ℂ) *ᵥ star l = 0 := by ext k; simp [mulVec, dotProduct]
  have hz : ((R l Mt).updateRow j0 0).det = 0 := det_eq_zero_of_row_eq_zero j0 (fun k => by simp)
  simp only [ThetaTermLineDerivative, R_row_self, h0, hz, mul_zero, add_zero]

theorem thCl (h1a : T1a) : ArtinGalois.ThetaKernelLeibniz.ThCl := by
  unfold ArtinGalois.ThetaKernelLeibniz.ThCl
  intro J _ _ _ α hα H hH B C
  have j0 : J := Classical.arbitrary J
  have hL := fd_hasSum h1a hα hH B C j0
  have hR : HasSum (fun l => ∑ j, fderiv ℂ (g α l) (Matrix.of H *ᵥ star l) (Matrix.of (B j) *ᵥ star l) *
      (R l (Function.update B j C)).det)
      (∑ j, fderiv ℂ (fun G => theta α G (Function.update B j C)) H (B j)) :=
    hasSum_sum fun j _ => fd_hasSum h1a hα hH (Function.update B j C) (B j) j0
  refine hL.unique (hR.congr_fun fun l => ?_)
  have hcr := congrArg (fderiv ℂ (g α l) (Matrix.of H *ᵥ star l)) (cramer_rows (R l B) (Matrix.of C *ᵥ star l))
  rw [map_sum] at hcr
  simp only [map_smul, smul_eq_mul] at hcr
  rw [mul_comm, ← hcr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R_update]; exact mul_comm _ _

end ArtinGaloisProofs.OmegaLeibnizTheta
