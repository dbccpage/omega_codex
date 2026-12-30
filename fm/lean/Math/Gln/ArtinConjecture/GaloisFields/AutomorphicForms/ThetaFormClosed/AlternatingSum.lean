import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormClosed.Smoothness
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizTheta
open ArtinGalois.Z ArtinGaloisProofs.ThetaSmoothness

theorem removeNth_succ_cycleRange {β : Type} {d : ℕ} (v : Fin (d + 1) → β) (k m : Fin d) :
    Fin.removeNth k.succ v (Fin.cycleRange k m) = Function.update (fun m' : Fin d => v m'.succ) k (v 0) m := by
  have : NeZero d := ⟨by have := m.isLt; omega⟩
  rcases lt_trichotomy m k with h | h | h
  · rw [Function.update_of_ne h.ne, Fin.removeNth_apply]
    congr 1; apply Fin.ext
    have hv := Fin.coe_cycleRange_of_lt h
    have hk := Fin.lt_def.1 h
    rw [Fin.succAbove]
    split_ifs with h2 <;> simp only [Fin.coe_castSucc, Fin.val_succ, Fin.lt_def] at h2 ⊢ <;> omega
  · subst h; rw [Function.update_self, Fin.removeNth_apply, Fin.cycleRange_self]; simp
  · rw [Function.update_of_ne h.ne', Fin.removeNth_apply, Fin.cycleRange_of_gt h]
    congr 1; apply Fin.ext
    have hk := Fin.lt_def.1 h
    rw [Fin.succAbove]
    split_ifs with h2 <;> simp only [Fin.coe_castSucc, Fin.val_succ, Fin.lt_def] at h2 ⊢ <;> omega

variable {J : Type} [Fintype J] [DecidableEq J]

theorem theta_perm (α : Frac J) (G : J → J → ℂ) {d : ℕ} (e : J ≃ Fin d) (σ : Equiv.Perm (Fin d))
    (w : Fin d → J → J → ℂ) :
    theta α G (fun j => w (σ (e j))) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * theta α G (fun j => w (e j)) := by
  rw [theta_eq, theta_eq, ← tsum_mul_left]
  congr 1; funext l
  have hR : R l (fun j => w (σ (e j))) = (R l (fun j => w (e j))).submatrix (e.symm.permCongr σ) id := by
    ext i k; simp [R, Equiv.permCongr_apply]
  rw [term_eq, term_eq, hR, det_permute, Equiv.Perm.sign_permCongr]; ring

theorem fderiv_theta_perm (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {H : J → J → ℂ} (hH : H ∈ Dom J) {d : ℕ}
    (e : J ≃ Fin d) (σ : Equiv.Perm (Fin d)) (w : Fin d → J → J → ℂ) (C : J → J → ℂ) :
    fderiv ℂ (fun G => theta α G (fun j => w (σ (e j)))) H C =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * fderiv ℂ (fun G => theta α G (fun j => w (e j))) H C := by
  have hf : (fun G => theta α G (fun j => w (σ (e j)))) =
      fun G => ((Equiv.Perm.sign σ : ℤ) : ℂ) * theta α G (fun j => w (e j)) := funext fun G => theta_perm α G e σ w
  rw [hf, fderiv_const_mul (theta_diffAt h1a hα hH _)]; rfl

theorem alt_sum (hCl : ArtinGalois.ThetaKernelLeibniz.ThCl) (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {H : J → J → ℂ}
    (hH : H ∈ Dom J) {d : ℕ} (e : J ≃ Fin d) (v : Fin (d + 1) → J → J → ℂ) :
    ∑ i : Fin (d + 1), (-1 : ℂ) ^ (i : ℕ) *
      fderiv ℂ (fun G => theta α G (fun j => Fin.removeNth i v (e j))) H (v i) = 0 := by
  rw [Fin.sum_univ_succ]
  set B : J → J → J → ℂ := fun j => v (e j).succ with hB
  have h0 : (fun j => Fin.removeNth 0 v (e j)) = B := by funext j; simp [hB, Fin.removeNth_zero, Fin.tail]
  have hcl := hCl J α hα H hH B (v 0)
  have hk : ∀ j : J, fderiv ℂ (fun G => theta α G (Function.update B j (v 0))) H (B j) =
      (-1 : ℂ) ^ ((e j : ℕ)) * fderiv ℂ (fun G => theta α G (fun j' => Fin.removeNth (e j).succ v (e j'))) H
        (v (e j).succ) := by
    intro j
    have hu : Function.update B j (v 0) = fun j' => Fin.removeNth (e j).succ v (Fin.cycleRange (e j) (e j')) := by
      funext j'
      rw [removeNth_succ_cycleRange]
      have := congrFun (update_comp_equiv_apply e (fun m' : Fin _ => v m'.succ) (e j) (v 0)) j'
      simp only [Equiv.symm_apply_apply] at this
      rw [← this]
    rw [hu, fderiv_theta_perm h1a hα hH e (Fin.cycleRange (e j)) (Fin.removeNth (e j).succ v), Fin.sign_cycleRange]
    push_cast; rfl
  rw [h0, hcl, Finset.sum_congr rfl fun j _ => hk j]
  rw [← Equiv.sum_comp e.symm (fun j => (-1 : ℂ) ^ ((e j : ℕ)) *
    fderiv ℂ (fun G => theta α G (fun j' => Fin.removeNth (e j).succ v (e j'))) H (v (e j).succ))]
  simp only [Equiv.apply_symm_apply, Fin.val_succ, pow_succ]
  rw [Fin.val_zero, pow_zero, one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ => by ring

end ArtinGaloisProofs.OmegaLeibnizTheta
