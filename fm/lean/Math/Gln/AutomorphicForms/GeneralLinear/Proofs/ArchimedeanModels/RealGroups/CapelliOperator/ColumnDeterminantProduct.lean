import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Equiv
open scoped IsMulCommutative

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliTranslationInvariance
open GeneralLinearForms.ArchimedeanModels

variable {R : Type} [Ring R] {n : ℕ}

theorem prod_T {ι : Type} (F F' : ι → R) (T : R) (h : ∀ b, F b * T = T * F' b) (l : List ι) :
    (l.map F).prod * T = T * (l.map F').prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons]; rw [mul_assoc, ih, ← mul_assoc, h, mul_assoc]

theorem columnDet_mul_eq_mul_columnDet (d d' : Fin n → Fin n → R) (T : R) (h : ∀ k b, d k b * T = T * d' k b) : columnDeterminant d * T = T * columnDeterminant d' := by
  unfold columnDeterminant
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, prod_T _ (fun b => d' (σ b) b) T (fun b => h _ _)]

theorem coe_det_eq_columnDet (S : Subring R) [IsMulCommutative S] (A : Matrix (Fin n) (Fin n) S) :
    ((Matrix.det A : S) : R) = columnDeterminant fun i j => (A i j : R) := by
  unfold columnDeterminant
  rw [Matrix.det_apply]
  have : ∀ x : S, (x : R) = S.subtype x := fun _ => rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, Fin.prod_univ_def, map_list_prod, List.map_map]
  rfl

theorem columnDet_sum_mul (d Y : Fin n → Fin n → R) (hdd : ∀ i j k l, d i j * d k l = d k l * d i j)
    (hYY : ∀ i j k l, Y i j * Y k l = Y k l * Y i j) (hdY : ∀ i j k l, d i j * Y k l = Y k l * d i j) :
    columnDeterminant (fun k b => ∑ c, Y b c * d k c) = columnDeterminant Y * columnDeterminant d := by
  let s : Set R := {x | (∃ i j, x = d i j) ∨ ∃ i j, x = Y i j}
  have hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    rintro x (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) y (⟨k, l, rfl⟩ | ⟨k, l, rfl⟩)
    · exact hdd _ _ _ _
    · exact hdY _ _ _ _
    · exact (hdY _ _ _ _).symm
    · exact hYY _ _ _ _
  have := Subring.isMulCommutative_closure (fun x hx y hy _ => hs x hx y hy)
  let D : Matrix (Fin n) (Fin n) (Subring.closure s) := fun i j => ⟨d i j, Subring.subset_closure (Or.inl ⟨i, j, rfl⟩)⟩
  let Z : Matrix (Fin n) (Fin n) (Subring.closure s) := fun i j => ⟨Y i j, Subring.subset_closure (Or.inr ⟨i, j, rfl⟩)⟩
  have h1 := coe_det_eq_columnDet (Subring.closure s) (D * Z.transpose)
  rw [Matrix.det_mul, Matrix.det_transpose, mul_comm, Subring.coe_mul, coe_det_eq_columnDet, coe_det_eq_columnDet] at h1
  rw [show columnDeterminant Y * columnDeterminant d = _ from h1]
  congr 1
  funext k b
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [show ∀ x : Subring.closure s, (x : R) = (Subring.closure s).subtype x from fun _ => rfl, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (hdY _ _ _ _).symm

end GeneralLinearForms.Proofs₂.CapelliTranslationInvariance
