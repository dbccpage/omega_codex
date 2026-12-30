import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.RegularElements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k : Type} [Field k]

theorem E0_val_eq_edge (C : Cut n) : (E0 C).1 = C.edge := rfl
theorem E1_val (C : Cut n) : (E1 C).1 = C.edge + 1 := rfl

theorem Up_mul_P_row (a : MatrixVectorAlgebra n k) {p : Mat n k} (hp : IsUpperOffBlock C.edge p) (m : Fin (n + 1)) :
    (Up a * p) (E0 C) m = a.y (E0 C) (E0 C) * p (E0 C) m := by
  rw [Matrix.mul_apply, sum_eq_single (E0 C) (fun j _ hj => ?_) (by simp), Up_diag]
  rw [Up_apply]
  split_ifs with h
  · rw [hp j m (fun h' => hj (Fin.ext (by simp only [Fin.le_def, E0_val_eq_edge] at h h' ⊢; omega)))]; ring
  · ring
theorem P_mul_Up_col {p : Mat n k} (hp : IsUpperOffBlock C.edge p) (b : MatrixVectorAlgebra n k) (i : Fin (n + 1)) :
    (p * Up b) i (E1 C) = p i (E1 C) * b.y (E1 C) (E1 C) := by
  rw [Matrix.mul_apply, sum_eq_single (E1 C) (fun j _ hj => ?_) (by simp), Up_diag]
  rw [Up_apply]
  split_ifs with h
  · rw [hp i j (fun h' => hj (Fin.ext (by simp only [Fin.le_def, E1_val] at h h' ⊢; omega)))]; ring
  · ring
theorem cornerP (a b : MatrixVectorAlgebra n k) {p : Mat n k} (hp : IsUpperOffBlock C.edge p) :
    (Up a * p * Up b) (E0 C) (E1 C) = a.y (E0 C) (E0 C) * p (E0 C) (E1 C) * b.y (E1 C) (E1 C) := by
  rw [P_mul_Up_col (isUpperOffBlock_upper_mul a hp), Up_mul_P_row a hp]
theorem cornerP' (a b : MatrixVectorAlgebra n k) : (Up a * upperOffBlockPart C.edge b.y) (E0 C) (E1 C) = a.y (E0 C) (E0 C) * b.y (E0 C) (E1 C) := by
  rw [Up_mul_P_row a (isUpperOffBlock_upperOffBlockPart _)]; simp [upperOffBlockPart, j0]

theorem Lo_mul_M_row (a : MatrixVectorAlgebra n k) {q : Mat n k} (hq : IsLowerOffBlock C.edge q) (m : Fin (n + 1)) :
    (Lo a * q) (E1 C) m = a.y (E1 C) (E1 C) * q (E1 C) m := by
  rw [Matrix.mul_apply, sum_eq_single (E1 C) (fun j _ hj => ?_) (by simp), Lo_diag]
  rw [Lo_apply]
  split_ifs with h
  · rw [hq j m (fun h' => hj (Fin.ext (by simp only [Fin.le_def, E1_val] at h h' ⊢; omega)))]; ring
  · ring
theorem M_mul_Lo_col {q : Mat n k} (hq : IsLowerOffBlock C.edge q) (b : MatrixVectorAlgebra n k) (i : Fin (n + 1)) :
    (q * Lo b) i (E0 C) = q i (E0 C) * b.y (E0 C) (E0 C) := by
  rw [Matrix.mul_apply, sum_eq_single (E0 C) (fun j _ hj => ?_) (by simp), Lo_diag]
  rw [Lo_apply]
  split_ifs with h
  · rw [hq i j (fun h' => hj (Fin.ext (by simp only [Fin.le_def, E0_val_eq_edge] at h h' ⊢; omega)))]; ring
  · ring
theorem cornerM (a b : MatrixVectorAlgebra n k) {q : Mat n k} (hq : IsLowerOffBlock C.edge q) :
    (Lo a * q * Lo b) (E1 C) (E0 C) = a.y (E1 C) (E1 C) * q (E1 C) (E0 C) * b.y (E0 C) (E0 C) := by
  rw [M_mul_Lo_col (isLowerOffBlock_lower_mul a hq), Lo_mul_M_row a hq]
theorem cornerM' (a b : MatrixVectorAlgebra n k) : (Lo a * lowerOffBlockPart C.edge b.y) (E1 C) (E0 C) = a.y (E1 C) (E1 C) * b.y (E1 C) (E0 C) := by
  rw [Lo_mul_M_row a (isLowerOffBlock_lowerOffBlockPart _)]; simp [lowerOffBlockPart, j0]

theorem Lo_mul_corner' (a b : MatrixVectorAlgebra n k) :
    (Lo a * Lo b) (E1 C) (E0 C) = a.y (E1 C) (E0 C) * b.y (E0 C) (E0 C) + a.y (E1 C) (E1 C) * b.y (E1 C) (E0 C) := by
  rw [Matrix.mul_apply, sum_eq_add (E0 C) (E1 C) (by simp [Fin.ext_iff, E0_val_eq_edge, E1_val]) (fun j _ hj => ?_) (by simp)
    (by simp), Lo_apply, Lo_apply, Lo_apply, Lo_apply]
  · simp [Fin.le_def, E0_val_eq_edge, E1_val]
  · rw [Lo_apply, Lo_apply]
    split_ifs with h1 h2 <;> first | ring1 | (exfalso; simp only [Fin.le_def, E0_val_eq_edge, E1_val, ne_eq, Fin.ext_iff] at *; omega)

theorem ofX_add (A B : Mat n k) : ofX (A + B) = ofX A + ofX B := Prod.ext (MatrixVectorAlgebra.ext (by simp [ofX]) fun j => by simp [ofX]) (by simp [ofX])
theorem ofX_sub (A B : Mat n k) : ofX (A - B) = ofX A - ofX B := Prod.ext (MatrixVectorAlgebra.ext (by simp [ofX]) fun j => by simp [ofX]) (by simp [ofX])
theorem ofX_smul (c : k) (A : Mat n k) : ofX (c • A) = c • ofX A := Prod.ext (MatrixVectorAlgebra.ext (by simp [ofX]) fun j => by simp [ofX]) (by simp [ofX])

variable {Γ : Type} [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)

theorem fixed_vec (g : Γ) {p q : Mat n k} (hp : IsUpperOffBlock C.edge p) (hq : IsLowerOffBlock C.edge q)
    (hd : (X g).y (E1 C) (E1 C) ≠ (X g).y (E0 C) (E0 C))
    (hP : Up (X g⁻¹) * p * Up (X g) - (sg C : k) • (Up (X g⁻¹) * upperOffBlockPart C.edge (X g).y) = p)
    (hM : Lo (X g⁻¹) * q * Lo (X g) + (sg C : k) • (Lo (X g⁻¹) * lowerOffBlockPart C.edge (X g).y) = q) :
    act X g (uT C k + ofX p + ofX q) = uT C k + ofX p + ofX q := by
  have h00 : (X g⁻¹).y (E0 C) (E0 C) * (X g).y (E0 C) (E0 C) = 1 := diag_inv_mul X g _
  have h11 : (X g⁻¹).y (E1 C) (E1 C) * (X g).y (E1 C) (E1 C) = 1 := diag_inv_mul X g _
  have hPc := congrFun (congrFun hP (E0 C)) (E1 C)
  rw [Matrix.sub_apply, Matrix.smul_apply, cornerP _ _ hp, cornerP', smul_eq_mul] at hPc
  have hMc := congrFun (congrFun hM (E1 C)) (E0 C)
  rw [Matrix.add_apply, Matrix.smul_apply, cornerM _ _ hq, cornerM', smul_eq_mul] at hMc
  have hLo := congrFun (congrFun (Lo_inv_mul X g) (E1 C)) (E0 C)
  rw [Lo_mul_corner', Matrix.one_apply_ne (by simp [Fin.ext_iff])] at hLo
  have hc : -(sg C : k) * ((X g⁻¹).y (E1 C) (E0 C) * (X g).y (E0 C) (E1 C))
      + (X g⁻¹).y (E1 C) (E0 C) * p (E0 C) (E1 C) * (X g).y (E1 C) (E1 C)
      + (X g⁻¹).y (E1 C) (E1 C) * q (E1 C) (E0 C) * (X g).y (E0 C) (E1 C) = 0 := by
    have hδ : (X g).y (E1 C) (E1 C) - (X g).y (E0 C) (E0 C) ≠ 0 := sub_ne_zero.2 hd
    refine (mul_eq_zero.1 ?_).resolve_right hδ
    linear_combination ((X g⁻¹).y (E1 C) (E0 C) * (X g).y (E1 C) (E1 C) * (X g).y (E0 C) (E0 C)) * hPc
      - ((X g⁻¹).y (E1 C) (E1 C) * (X g).y (E0 C) (E1 C) * (X g).y (E1 C) (E1 C)) * hMc
      + (sg C : k) * (X g).y (E0 C) (E1 C) * hLo
      - (X g⁻¹).y (E1 C) (E0 C) * (X g).y (E1 C) (E1 C)
          * (p (E0 C) (E1 C) * (X g).y (E1 C) (E1 C) - (sg C : k) * (X g).y (E0 C) (E1 C)) * h00
      + (X g⁻¹).y (E1 C) (E1 C) * (X g).y (E0 C) (E1 C)
          * (q (E1 C) (E0 C) * (X g).y (E0 C) (E0 C) + (sg C : k) * (X g).y (E1 C) (E0 C)) * h11
  rw [map_add, map_add, action_eq_offBlock_expansion, act_ofX_of_isUpperOffBlock X g hp, act_ofM X g hq]
  conv_rhs => rw [← hP, ← hM]
  rw [ofX_sub, ofX_add, ofX_smul, ofX_smul]
  linear_combination (norm := module) hc • edgeElement C k

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
