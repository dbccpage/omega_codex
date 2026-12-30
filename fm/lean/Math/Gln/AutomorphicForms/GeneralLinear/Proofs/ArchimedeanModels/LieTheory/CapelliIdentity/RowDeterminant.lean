import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Equiv MulOpposite

namespace GeneralLinearForms.Proofs₂.CapelliIdentityRowDeterminant
open GeneralLinearForms.ArchimedeanModels
variable {R : Type} [Ring R] {n : ℕ}

theorem prod_op (F : Fin n → R) : ((List.finRange n).map fun b => op (F b)).prod =
    op (((List.finRange n).map fun a => F (Fin.rev a)).prod) := by
  rw [op_list_prod, List.map_map, ← List.map_reverse, List.finRange_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp

theorem op_sum' {ι : Type} (s : Finset ι) (f : ι → R) : op (∑ i ∈ s, f i) = ∑ i ∈ s, op (f i) :=
  map_sum (opAddEquiv : R ≃+ Rᵐᵒᵖ) f s

theorem columnDet_op (A : Fin n → Fin n → R) : columnDeterminant (fun a b => op (A a b)) =
    op (∑ σ : Perm (Fin n), (σ.sign : ℤ) •
      ((List.finRange n).map fun a => A (σ (Fin.rev a)) (Fin.rev a)).prod) := by
  simp only [columnDeterminant, op_sum', op_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_op fun b => A (σ b) b]

theorem sum_perm_rev_eq_sign_smul_columnDet (A : Fin n → Fin n → R) : ∑ σ : Perm (Fin n), (σ.sign : ℤ) •
      ((List.finRange n).map fun a => A (σ (Fin.rev a)) a).prod =
    ((Fin.revPerm : Perm (Fin n)).sign : ℤ) • columnDeterminant A := by
  rw [columnDeterminant, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, Perm.sign_mul, Perm.mul_apply, Fin.revPerm_apply, smul_smul, Fin.rev_rev]
  congr 1
  rw [Units.val_mul, mul_comm]

theorem sum_perm_rev_rev_eq_rowDet (B : Fin n → Fin n → R) : ∑ σ : Perm (Fin n), (σ.sign : ℤ) •
      ((List.finRange n).map fun a => B a (Fin.rev (σ (Fin.rev a)))).prod = rdt B := by
  rw [rdt, ← Equiv.sum_comp ((Equiv.mulRight (Fin.revPerm : Perm (Fin n))).trans
    (Equiv.mulLeft (Fin.revPerm : Perm (Fin n))))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft, Perm.sign_mul,
    Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
  congr 1
  rw [Units.val_mul, Units.val_mul, mul_comm, mul_assoc, Int.units_coe_mul_self, mul_one]

theorem main : CapelliIdentityColumns → CapelliIdentityRows := by
  intro h0 R _ n x d hW
  obtain ⟨hx, hd, hc⟩ := hW
  have h := h0 Rᵐᵒᵖ n (fun k a => op (d k (Fin.rev a))) (fun k a => op (x k (Fin.rev a)))
    ⟨fun i j k l => by simp only [← op_mul, hd], fun i j k l => by simp only [← op_mul, hx],
     fun i j k l => by
      simp only [← op_mul, ← op_sub, hc, Fin.rev_inj]
      by_cases e : i = k ∧ j = l
      · rw [if_pos e, if_pos ⟨e.1.symm, e.2.symm⟩, op_one]
      · rw [if_neg e, if_neg fun e' => e ⟨e'.1.symm, e'.2.symm⟩, op_zero]⟩
  have e1 : (fun a b : Fin n => PolarisationOperator (fun k a => op (d k (Fin.rev a))) (fun k a => op (x k (Fin.rev a))) a b +
      if a = b then (((n - 1 - b.val : ℕ) : Rᵐᵒᵖ)) else 0) =
      fun a b => op (PolarisationOperator x d (Fin.rev b) (Fin.rev a) + if a = b then ((n - 1 - b.val : ℕ) : R) else 0) := by
    funext a b
    simp only [PolarisationOperator, op_add, op_sum', op_mul]
    split_ifs <;> simp
  rw [e1, columnDet_op, columnDet_op, columnDet_op] at h
  simp only [Fin.rev_rev] at h
  rw [sum_perm_rev_eq_sign_smul_columnDet, sum_perm_rev_eq_sign_smul_columnDet, ← op_mul, smul_mul_smul_comm, Int.units_coe_mul_self, one_smul] at h
  rw [← op_injective h, ← sum_perm_rev_rev_eq_rowDet]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  refine List.map_congr_left fun a _ => ?_
  have e2 : n - 1 - (Fin.rev a).val = a.val := by rw [Fin.val_rev]; omega
  rw [e2]
  congr 1
  by_cases e : σ (Fin.rev a) = Fin.rev a
  · rw [if_pos e, if_pos (by rw [e, Fin.rev_rev])]
  · rw [if_neg e, if_neg fun e' => e (by simpa using (congrArg Fin.rev e').symm)]

end GeneralLinearForms.Proofs₂.CapelliIdentityRowDeterminant
