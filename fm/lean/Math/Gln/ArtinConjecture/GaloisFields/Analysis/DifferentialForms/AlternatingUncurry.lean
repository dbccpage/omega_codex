import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false
open Equiv

namespace ArtinGaloisProofs.OmegaLeibnizWedge

theorem absorb {E G : Type*} [AddCommGroup G] {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K]
    (h : Perm K → Perm ι) (hs : ∀ ρ, Perm.sign (h ρ) = Perm.sign ρ)
    (f : (ι → E) → G) (v : ι → E) :
    ∑ σ : Perm ι, Perm.sign σ • ∑ ρ : Perm K, Perm.sign ρ • f (fun x => v (σ (h ρ x))) =
      Fintype.card (Perm K) • ∑ σ : Perm ι, Perm.sign σ • f (fun x => v (σ x)) := by
  rw [← Finset.card_univ, ← Finset.sum_const]
  have key : ∀ ρ : Perm K, ∑ σ : Perm ι, Perm.sign σ • f (fun x => v (σ x)) =
      ∑ σ : Perm ι, Perm.sign ρ • Perm.sign σ • f (fun x => v (σ (h ρ x))) := by
    intro ρ
    rw [← Equiv.sum_comp (Equiv.mulRight (h ρ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight, Perm.sign_mul, hs, Perm.mul_apply, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl fun ρ _ => key ρ, Finset.sum_comm]
  simp only [Finset.smul_sum, smul_smul, mul_comm]

theorem altUncurry {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : ℕ} (g : E → E [⋀^Fin n]→L[ℝ] G) (v : Fin (n + 1) → E) :
    ∑ σ : Perm (Fin (n + 1)), Perm.sign σ • g (v (σ 0)) (fun j => v (σ j.succ)) =
      n.factorial • ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • g (v i) (i.removeNth v) := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.Perm.decomposeFin.symm_sign]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hperm : ∀ τ : Perm (Fin n), g (v p) (fun j => v (swap 0 p (τ j).succ)) =
      Perm.sign τ • g (v p) (fun j => v (swap 0 p j.succ)) := fun τ =>
    (g (v p)).toAlternatingMap.map_perm (fun j => v (swap 0 p j.succ)) τ
  simp only [hperm, smul_smul, mul_assoc, Int.units_mul_self, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  congr 1
  clear hperm
  revert p
  refine Fin.cases ?_ ?_
  · intro _; simp; rfl
  · intro k _
    cases n with
    | zero => exact k.elim0
    | succ m =>
      have hw : (fun j => v (swap 0 k.succ j.succ)) =
          k.insertNth (v 0) (k.removeNth (fun j => v j.succ)) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          rw [Fin.insertNth_apply_succAbove, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun h => Fin.succAbove_ne k j' (Fin.succ_injective _ h))]
          rfl
      have hc : Matrix.vecCons (v 0) (k.removeNth (fun j => v j.succ)) = k.succ.removeNth v := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [Fin.removeNth]
        · intro j; simp [Fin.removeNth, Fin.succ_succAbove_succ]
      rw [hw, ContinuousAlternatingMap.map_insertNth, hc]
      simp [Fin.succ_ne_zero, Units.smul_def, smul_smul, pow_succ]

end ArtinGaloisProofs.OmegaLeibnizWedge
