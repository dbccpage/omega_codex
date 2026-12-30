import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.LeftFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitBoundedCoordinates
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SplitOrbitalJointIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)
variable {n r j : ℕ}

theorem hasBoundedEntriesOn_splitBlockSectionMatrix {α : Type} {s : Set α} {X : α → Fin (j - r) × Fin r → Q.x.K} {yd : α → QL.TYd n r j → Q.x.K}
    {yk : α → QL.TYk n r j → Q.x.K} (hX : ∀ t, Bd s (fun x => X x t)) (hd : ∀ t, Bd s (fun x => yd x t))
    (hk : ∀ t, Bd s (fun x => yk x t)) : HasBoundedEntriesOn s (fun x => Q.splitBlockSectionMatrix n r j (X x) (yd x) (yk x) (fun _ => 0)) := by
  intro i c
  by_cases h0 : i = c
  · exact (bd_const 1).congr fun x _ => by simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_pos h0]
  by_cases h1 : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val
  · by_cases h2 : j - r ≤ i.val - r ∧ n - 2 * r + (j + r - n) ≤ c.val - r
    · exact (hk ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2.1, h2.2⟩).congr
        fun x _ => by simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg h0, dif_pos h1, dif_pos h2]
    · exact (hd ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2⟩).congr
        fun x _ => by simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg h0, dif_pos h1, dif_neg h2]
  by_cases h3 : r ≤ i.val ∧ i.val < j ∧ c.val < r
  · exact (hX (⟨i.val - r, by omega⟩, ⟨c.val, h3.2.2⟩)).congr
      fun x _ => by simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg h0, dif_neg h1, dif_pos h3]
  · exact (bd_const 0).congr fun x _ => by
      simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg h0, dif_neg h1, dif_neg h3]
      split_ifs <;> rfl

theorem hasBoundedEntriesOn_upperRightUnipotent {α : Type} {s : Set α} {z : α → Fin r × Fin (n - j - 1) → Q.x.K} (hz : ∀ t, Bd s (fun x => z x t)) :
    HasBoundedEntriesOn s (fun x => Q.nZS n r j (z x)) := by
  intro i c
  simp only [QS.nZS, Matrix.of_apply]
  split_ifs <;> first | exact bd_const _ | exact hz _

theorem hasBoundedEntriesOn_upperLeftBlockEmbed {α : Type} {s : Set α} {M : α → Matrix (Fin r) (Fin r) Q.x.K} (hM : HasBoundedEntriesOn s M) :
    HasBoundedEntriesOn s (fun x => upperLeftBlockEmbed n (M x)) := by
  intro i c
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  split_ifs <;> first | exact bd_const _ | exact hM _ _

theorem splitBlockSectionMatrix_apply_lowerLeft (hrj : r ≤ j) (hjn : j < n) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (t : Fin (j - r) × Fin r) :
    Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) ⟨r + t.1.val, by omega⟩ ⟨t.2.val, by omega⟩ = X t := by
  have h1 := t.1.isLt
  have h2 := t.2.isLt
  have hne : (⟨r + t.1.val, by omega⟩ : Fin n) ≠ ⟨t.2.val, by omega⟩ := by
    intro e; simp only [Fin.mk.injEq] at e; omega
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg hne]
  rw [dif_neg (by (first | omega | (simp only [Fin.val_mk] at *; omega))), dif_pos ⟨by (first | omega | (simp only [Fin.val_mk] at *; omega)), by (first | omega | (simp only [Fin.val_mk] at *; omega)), by (first | omega | (simp only [Fin.val_mk] at *; omega))⟩]
  congr 1
  ext <;> simp

theorem splitBlockSectionMatrix_apply_deltaCoord (hrn : r ≤ n) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (p : QL.TYd n r j) :
    Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ = yd p := by
  have h1 := p.1.1.isLt
  have h2 := p.1.2.isLt
  have h3 : p.1.1.val < p.1.2.val := p.2.1
  have h4 := p.2.2
  have hne : (⟨r + p.1.1.val, by omega⟩ : Fin n) ≠ ⟨r + p.1.2.val, by omega⟩ := by
    intro e; simp only [Fin.mk.injEq] at e; omega
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg hne]
  rw [dif_pos ⟨by (first | omega | (simp only [Fin.val_mk] at *; omega)), by (first | omega | (simp only [Fin.val_mk] at *; omega)), by (first | omega | (simp only [Fin.val_mk] at *; omega))⟩]
  rw [dif_neg (by simp only [Nat.add_sub_cancel_left]; exact h4)]
  congr 1
  apply Subtype.ext
  ext <;> simp

theorem splitBlockSectionMatrix_apply_baseCoord (hrn : r ≤ n) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (p : QL.TYk n r j) :
    Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩ = yk p := by
  have h1 := p.1.1.isLt
  have h2 := p.1.2.isLt
  have h3 : p.1.1.val < p.1.2.val := p.2.1
  have h4 := p.2.2
  have hne : (⟨r + p.1.1.val, by omega⟩ : Fin n) ≠ ⟨r + p.1.2.val, by omega⟩ := by
    intro e; simp only [Fin.mk.injEq] at e; omega
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg hne]
  rw [dif_pos ⟨by (first | omega | (simp only [Fin.val_mk] at *; omega)), by (first | omega | (simp only [Fin.val_mk] at *; omega)), by (first | omega | (simp only [Fin.val_mk] at *; omega))⟩]
  rw [dif_pos (by simp only [Nat.add_sub_cancel_left]; exact h4)]
  congr 1
  apply Subtype.ext
  ext <;> simp

abbrev Lo (n r j : ℕ) (yk : QL.TYk n r j → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0)

theorem Lo_bd {α : Type} {s : Set α} {yk : α → QL.TYk n r j → Q.x.K} (hk : ∀ t, Bd s (fun x => yk x t)) :
    HasBoundedEntriesOn s (fun x => Lo Q n r j (yk x)) :=
  hasBoundedEntriesOn_splitBlockSectionMatrix Q (X := fun _ => 0) (yd := fun _ => 0) (yk := yk) (fun t => bd_const 0) (fun t => bd_const 0) hk

theorem Lo_left (yk : QL.TYk n r j → Q.x.K) (i l : Fin n) (hi : r ≤ i.val) (hl : l.val < r) : Lo Q n r j yk i l = 0 := by
  have hne : i ≠ l := fun e => by subst e; omega
  simp only [Lo, QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg hne]
  split_ifs <;> first | rfl | omega

theorem lowerBlockFactor_blockTriangular (yk : QL.TYk n r j → Q.x.K) : (Lo Q n r j yk).BlockTriangular id := by
  intro i l h
  have hne : i ≠ l := fun e => by subst e; exact lt_irrefl _ h
  simp only [id] at h
  simp only [Lo, QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg hne]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.lt_def] at *; omega)

theorem Lo_det (yk : QL.TYk n r j → Q.x.K) : (Lo Q n r j yk).det = 1 := det_splitBlockSectionMatrix_eq_one Q n r j 0 0 yk

theorem Lo_inv_top (yk : QL.TYk n r j → Q.x.K) (c i : Fin n) (hc : c.val < r) :
    (Lo Q n r j yk)⁻¹ c i = if c = i then 1 else 0 := by
  have hu : IsUnit (Lo Q n r j yk).det := by rw [Lo_det]; exact isUnit_one
  have e := congrFun (congrFun (Matrix.mul_nonsing_inv _ hu) c) i
  rw [Matrix.mul_apply, Finset.sum_eq_single c, Lo, splitBlockSectionMatrix_apply_of_row_lt Q _ _ _ c c hc, if_pos rfl, one_mul] at e
  · rw [e, Matrix.one_apply]
  · intro l _ hl; rw [Lo, splitBlockSectionMatrix_apply_of_row_lt Q _ _ _ c l hc, if_neg (Ne.symm hl), zero_mul]
  · simp

theorem lowerBlockFactor_inv_apply_of_lt (yk : QL.TYk n r j → Q.x.K) (l i : Fin n) (h : i < l) : (Lo Q n r j yk)⁻¹ l i = 0 := by
  have hu : IsUnit (Lo Q n r j yk).det := by rw [Lo_det]; exact isUnit_one
  letI := Matrix.invertibleOfIsUnitDet _ hu
  exact Matrix.blockTriangular_inv_of_blockTriangular (lowerBlockFactor_blockTriangular Q yk) h

theorem conj_upperRightUnipotent_apply_of_le_or_le (hrj : r ≤ j) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (c i : Fin n)
    (h : r ≤ c.val ∨ i.val ≤ j) :
    (Lo Q n r j yk * Q.nZS n r j z * (Lo Q n r j yk)⁻¹) c i = if c = i then 1 else 0 := by
  have hu : IsUnit (Lo Q n r j yk).det := by rw [Lo_det]; exact isUnit_one
  by_cases hc : r ≤ c.val
  · have hT : ∀ l, (Lo Q n r j yk * Q.nZS n r j z) c l = Lo Q n r j yk c l := by
      intro l
      rw [Matrix.mul_apply, Finset.sum_eq_single l]
      · rw [upperRightUnipotent_apply_of_le_or_le Q z l l (by omega)]
        by_cases hl : r ≤ l.val
        · rw [if_pos rfl, mul_one]
        · rw [Lo_left Q yk c l hc (by omega), zero_mul]
      · intro m _ hm
        by_cases hm' : r ≤ m.val
        · rw [upperRightUnipotent_apply_of_le_or_le Q z m l (Or.inl hm'), if_neg hm, mul_zero]
        · rw [Lo_left Q yk c m hc (by omega), zero_mul]
      · simp
    rw [Matrix.mul_apply]
    simp only [hT]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
  · have hi : i.val ≤ j := h.resolve_left hc
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single c]
    · rw [Lo, splitBlockSectionMatrix_apply_of_row_lt Q _ _ _ c c (by omega), if_pos rfl, one_mul, Matrix.mul_apply, Finset.sum_eq_single c]
      · rw [upperRightUnipotent_apply_of_le_or_le Q z c c (by omega), if_pos rfl, one_mul, Lo_inv_top Q yk c i (by omega)]
      · intro l _ hl
        by_cases hl' : l.val ≤ j
        · rw [upperRightUnipotent_apply_of_le_or_le Q z c l (Or.inr hl'), if_neg (Ne.symm hl), zero_mul]
        · rw [lowerBlockFactor_inv_apply_of_lt Q yk l i (by rw [Fin.lt_def]; omega), mul_zero]
      · simp
    · intro l _ hl
      rw [Lo, splitBlockSectionMatrix_apply_of_row_lt Q _ _ _ c l (by omega), if_neg (Ne.symm hl), zero_mul]
    · simp

end ArtinGaloisProofs.OrbitBoundedCoordinates
