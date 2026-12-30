import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.RayFormDifferentiable
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

lemma tail_cycle {E : Type} {m : ℕ} (B : Fin (m + 1) → E) (k : Fin m) :
    Function.update (Fin.tail B) k (B 0) = (Fin.removeNth k.succ B) ∘ Fin.cycleRange k := by
  funext i
  simp only [Function.comp_apply, Fin.removeNth, Fin.succAbove_cycleRange]
  by_cases h : i = k
  · subst h; simp [Equiv.swap_apply_right]
  · rw [Function.update_of_ne h, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i)
      (fun h' => h (Fin.succ_injective _ h'))]
    rfl

section closed
variable {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (j0 : J) (e : Fin m ≃ {j : J // j ≠ j0})
  (h1a : T1a) (h1b : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α)

lemma sum_ne (f : J → ℂ) : ∑ j with j ≠ j0, f j = ∑ k : Fin m, f (e k) := by
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (e.sum_comp (fun x => f x)).symm

include h1a h1b hα in
lemma rho_closed (h2 : T2) {H : J → J → ℂ} (hH : H ∈ Dom J) : extDeriv (rho j0 e h1a h1b hα) H = 0 := by
  ext B
  rw [extDeriv_apply (rho_diff j0 e h1a h1b hα h2 hH)]
  have hnhds := ArtinGaloisProofs.ThetaSmoothness.dom_open.mem_nhds hH
  have key : ∀ W : Fin m → J → J → ℂ, ∀ v, fderiv ℝ (fun G => rho j0 e h1a h1b hα G W) H v =
      fderiv ℂ (fun G => ray j0 α G (Aof j0 e W)) H v := by
    intro W v
    have hev : (fun G => rho j0 e h1a h1b hα G W) =ᶠ[𝓝 H] fun G => ray j0 α G (Aof j0 e W) := by
      filter_upwards [hnhds] with G hG; exact rho_apply j0 e h1a h1b hα hG W
    rw [hev.fderiv_eq, (differentiableAt_ray j0 h1a h1b hα h2 hH _).fderiv_restrictScalars ℝ]; rfl
  simp only [key]
  set B' : J → J → J → ℂ := Function.update (Aof j0 e (Fin.tail B)) j0 (B 0) with hB'
  have hT := ((h2 h1a h1b) J α hα j0).2 H hH B'
  have hB'0 : B' j0 = B 0 := by rw [hB', Function.update_self]
  have hB'k : ∀ k, B' (e k) = B k.succ := fun k => by rw [hB', Function.update_of_ne (e k).2, Aof_e]; rfl
  have hl : (fun G => ray j0 α G B') = fun G => ray j0 α G (Aof j0 e (Fin.tail B)) :=
    funext fun G => ray_update_self j0 α G _ _
  have hr : ∀ k : Fin m, fderiv ℂ (fun G => ray j0 α G (Function.update B' (e k) (B' j0))) H (B' (e k)) =
      (-1) ^ (k : ℕ) * fderiv ℂ (fun G => ray j0 α G (Aof j0 e (Fin.removeNth k.succ B))) H (B k.succ) := by
    intro k
    have hev : (fun G => ray j0 α G (Function.update B' (e k) (B' j0))) =ᶠ[𝓝 H]
        fun G => (-1 : ℂ) ^ (k : ℕ) * ray j0 α G (Aof j0 e (Fin.removeNth k.succ B)) := by
      filter_upwards [hnhds] with G hG
      have hp : rho j0 e h1a h1b hα G (Fin.removeNth k.succ B ∘ Fin.cycleRange k) =
          Equiv.Perm.sign (Fin.cycleRange k) • rho j0 e h1a h1b hα G (Fin.removeNth k.succ B) :=
        (rho j0 e h1a h1b hα G).toAlternatingMap.map_perm _ _
      rw [rho_apply j0 e h1a h1b hα hG, rho_apply j0 e h1a h1b hα hG, Fin.sign_cycleRange] at hp
      rw [hB'0, hB', Function.update_comm (Ne.symm (e k).2), ray_update_self, ← Aof_update, tail_cycle, hp]
      simp [Units.smul_def]
    rw [hev.fderiv_eq, fderiv_const_mul (differentiableAt_ray j0 h1a h1b hα h2 hH _), hB'k]
    rfl
  rw [hl, sum_ne j0 e] at hT
  simp only [hr] at hT
  rw [hB'0] at hT
  rw [Fin.sum_univ_succ, Fin.removeNth_zero, hT, show (0 : (J → J → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ) B = 0 from rfl]
  simp only [Fin.val_zero, pow_zero, one_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [Fin.val_succ, pow_succ]
  rw [zsmul_eq_mul]
  push_cast
  ring

end closed
end ArtinGaloisProofs.RayFormClosedness
