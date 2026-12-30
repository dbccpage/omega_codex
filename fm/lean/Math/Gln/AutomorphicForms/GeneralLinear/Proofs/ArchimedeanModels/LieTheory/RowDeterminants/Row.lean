import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Equiv

namespace GeneralLinearForms.Proofs₂.RowDeterminantRow
open GeneralLinearForms.ArchimedeanModels

theorem main : St_row := by
  intro R _ n A
  unfold rdt
  rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hl : ∀ σ : Perm (Fin (n + 1)), ((List.finRange (n + 1)).map fun a => A a (σ a)).prod =
      A 0 (σ 0) * ((List.finRange n).map fun a => A a.succ (σ a.succ)).prod := by
    intro σ
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    rfl
  simp only [hl, Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ, Perm.decomposeFin.symm_sign]
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Fin.cases ?_ (fun i => ?_) p
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [if_true, one_mul, Equiv.swap_self, Equiv.refl_apply, Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, mul_smul_comm]
  · refine Fintype.sum_equiv (Equiv.mulLeft i.cycleRange) _ _ fun e => ?_
    simp only [Equiv.coe_mulLeft, Perm.mul_apply, Fin.succAbove_cycleRange, Perm.sign_mul, Fin.sign_cycleRange, Fin.val_succ, if_neg (Fin.succ_ne_zero i)]
    rw [mul_smul_comm, mul_smul_comm, smul_smul]
    congr 1
    push_cast
    rw [pow_succ]
    have : ((-1 : ℤ) ^ (i : ℕ)) * ((-1 : ℤ) ^ (i : ℕ)) = 1 := by rw [← mul_pow]; simp
    linear_combination ((e.sign : ℤ)) * this

end GeneralLinearForms.Proofs₂.RowDeterminantRow
