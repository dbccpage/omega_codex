import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.Stabiliser
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

def SectionLowerLeftBlock (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i s =>
  if h : r ≤ i.val ∧ i.val < j ∧ s.val < r then X (⟨i.val - r, by omega⟩, ⟨s.val, h.2.2⟩) else 0

def SectionStrictUpperPart (n r j : ℕ) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val then
    (if h2 : j - r ≤ i.val - r ∧ n - 2 * r + (j + r - n) ≤ c.val - r then
      yk ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2.1, h2.2⟩
    else yd ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2⟩)
  else 0

def SectionUpperRightBlock (n r j : ℕ) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : i.val < r ∧ j - 1 + 1 ≤ c.val then z (⟨i.val, h.1⟩, ⟨c.val - (j - 1) - 1, by have := c.isLt; omega⟩) else 0

theorem u_eq {n r j : ℕ} (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) = 1 + SectionLowerLeftBlock Q n r j X + SectionStrictUpperPart Q n r j yd yk := by
  refine Matrix.ext fun i c => ?_
  simp only [QS.splitBlockSectionMatrix, SectionLowerLeftBlock, SectionStrictUpperPart, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; subst_vars; omega) | simp

theorem upperRightUnipotent_eq_one_add {n r j : ℕ} (hr : r ≤ j) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    Q.nZS n r (j - 1) z = 1 + SectionUpperRightBlock Q n r j z := by
  refine Matrix.ext fun i c => ?_
  simp only [QS.nZS, SectionUpperRightBlock, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; subst_vars; omega) | simp

theorem Lx_zero_eq_zero {n r j : ℕ} : SectionLowerLeftBlock Q n r j 0 = 0 := by
  refine Matrix.ext fun i c => ?_
  simp only [SectionLowerLeftBlock, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl

theorem mul_zero_of {n : ℕ} {K : Type*} [CommRing K] (A B : Matrix (Fin n) (Fin n) K) (S : Fin n → Prop)
    (hA : ∀ i s, ¬ S s → A i s = 0) (hB : ∀ s c, S s → B s c = 0) : A * B = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h : S s
  · rw [hB s c h, mul_zero]
  · rw [hA i s h, zero_mul]

theorem mul_zero_of' {n : ℕ} {K : Type*} [CommRing K] (A B : Matrix (Fin n) (Fin n) K) (h : A * B = 0)
    (M : Matrix (Fin n) (Fin n) K) : A * (B * M) = 0 := by
  rw [← Matrix.mul_assoc, h, Matrix.zero_mul]

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
variable (X X₂ : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
  (z z₂ : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) (v v₂ : Fin r → Q.x.K) (c c₂ : Fin (j - 1 + r - n + 1) → Q.x.K)
include h2r hr0 hrj hjn hnj

theorem lowerLeft_mul_lowerLeft : SectionLowerLeftBlock Q n r j X * SectionLowerLeftBlock Q n r j X₂ = 0 :=
  mul_zero_of _ _ (fun s => s.val < r) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem lowerLeft_mul_lowerLeft_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionLowerLeftBlock Q n r j X * (SectionLowerLeftBlock Q n r j X₂ * M) = 0 :=
  by rw [← Matrix.mul_assoc, lowerLeft_mul_lowerLeft Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem lowerLeft_mul_upperTri : SectionLowerLeftBlock Q n r j X * SectionStrictUpperPart Q n r j yd yk = 0 :=
  mul_zero_of _ _ (fun s => s.val < r) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem lowerLeft_mul_upperTri_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionLowerLeftBlock Q n r j X * (SectionStrictUpperPart Q n r j yd yk * M) = 0 :=
  by rw [← Matrix.mul_assoc, lowerLeft_mul_upperTri Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem YuZ : SectionStrictUpperPart Q n r j yd yk * SectionUpperRightBlock Q n r j z = 0 :=
  mul_zero_of _ _ (fun s => r ≤ s.val) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem strictUpper_mul_upperRight_mul_eq_zero (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionStrictUpperPart Q n r j yd yk * (SectionUpperRightBlock Q n r j z * M) = 0 :=
  by rw [← Matrix.mul_assoc, YuZ Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem upperTri_mul_column : SectionStrictUpperPart Q n r j yd yk * NCm Q n r j v = 0 :=
  mul_zero_of _ _ (fun s => r ≤ s.val) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem upperTri_mul_column_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionStrictUpperPart Q n r j yd yk * (NCm Q n r j v * M) = 0 :=
  by rw [← Matrix.mul_assoc, upperTri_mul_column Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem upperTri_mul_cornerBlock : SectionStrictUpperPart Q n r j yd yk * CornerNilpotentPart Q n r c = 0 :=
  mul_zero_of _ _ (fun s => r ≤ s.val) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem upperTri_mul_cornerBlock_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionStrictUpperPart Q n r j yd yk * (CornerNilpotentPart Q n r c * M) = 0 :=
  by rw [← Matrix.mul_assoc, upperTri_mul_cornerBlock Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem ZLx : SectionUpperRightBlock Q n r j z * SectionLowerLeftBlock Q n r j X = 0 :=
  mul_zero_of _ _ (fun s => j - 1 + 1 ≤ s.val) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem upperRight_mul_lowerLeft_mul_eq_zero (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionUpperRightBlock Q n r j z * (SectionLowerLeftBlock Q n r j X * M) = 0 :=
  by rw [← Matrix.mul_assoc, ZLx Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem upperRightBlock_mul_upperRightBlock : SectionUpperRightBlock Q n r j z * SectionUpperRightBlock Q n r j z₂ = 0 :=
  mul_zero_of _ _ (fun s => j - 1 + 1 ≤ s.val) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem ZZ' (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionUpperRightBlock Q n r j z * (SectionUpperRightBlock Q n r j z₂ * M) = 0 :=
  by rw [← Matrix.mul_assoc, upperRightBlock_mul_upperRightBlock Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem upperRight_mul_column : SectionUpperRightBlock Q n r j z * NCm Q n r j v = 0 :=
  mul_zero_of _ _ (fun s => j - 1 + 1 ≤ s.val) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem upperRight_mul_column_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionUpperRightBlock Q n r j z * (NCm Q n r j v * M) = 0 :=
  by rw [← Matrix.mul_assoc, upperRight_mul_column Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem ZNb : SectionUpperRightBlock Q n r j z * CornerNilpotentPart Q n r c = 0 :=
  mul_zero_of _ _ (fun s => j - 1 + 1 ≤ s.val) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem upperRight_mul_nilpotent_mul_eq_zero (M : Matrix (Fin n) (Fin n) Q.x.K) : SectionUpperRightBlock Q n r j z * (CornerNilpotentPart Q n r c * M) = 0 :=
  by rw [← Matrix.mul_assoc, ZNb Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem column_mul_lowerLeft : NCm Q n r j v * SectionLowerLeftBlock Q n r j X = 0 :=
  mul_zero_of _ _ (fun s => s.val = j) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem column_mul_lowerLeft_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : NCm Q n r j v * (SectionLowerLeftBlock Q n r j X * M) = 0 :=
  by rw [← Matrix.mul_assoc, column_mul_lowerLeft Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem column_mul_upperRight : NCm Q n r j v * SectionUpperRightBlock Q n r j z = 0 :=
  mul_zero_of _ _ (fun s => s.val = j) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem column_mul_upperRight_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : NCm Q n r j v * (SectionUpperRightBlock Q n r j z * M) = 0 :=
  by rw [← Matrix.mul_assoc, column_mul_upperRight Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem column_mul_column : NCm Q n r j v * NCm Q n r j v₂ = 0 :=
  mul_zero_of _ _ (fun s => s.val = j) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem column_mul_column_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : NCm Q n r j v * (NCm Q n r j v₂ * M) = 0 :=
  by rw [← Matrix.mul_assoc, column_mul_column Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem column_mul_cornerBlock : NCm Q n r j v * CornerNilpotentPart Q n r c = 0 :=
  mul_zero_of _ _ (fun s => s.val = j) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem column_mul_cornerBlock_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : NCm Q n r j v * (CornerNilpotentPart Q n r c * M) = 0 :=
  by rw [← Matrix.mul_assoc, column_mul_cornerBlock Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem cornerBlock_mul_lowerLeft : CornerNilpotentPart Q n r c * SectionLowerLeftBlock Q n r j X = 0 :=
  mul_zero_of _ _ (fun s => s.val = j - 1 + r - n + 1) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem cornerBlock_mul_lowerLeft_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : CornerNilpotentPart Q n r c * (SectionLowerLeftBlock Q n r j X * M) = 0 :=
  by rw [← Matrix.mul_assoc, cornerBlock_mul_lowerLeft Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem cornerBlock_mul_upperTri : CornerNilpotentPart Q n r c * SectionStrictUpperPart Q n r j yd yk = 0 :=
  mul_zero_of _ _ (fun s => s.val = j - 1 + r - n + 1) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem cornerBlock_mul_upperTri_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : CornerNilpotentPart Q n r c * (SectionStrictUpperPart Q n r j yd yk * M) = 0 :=
  by rw [← Matrix.mul_assoc, cornerBlock_mul_upperTri Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem cornerBlock_mul_cornerBlock : CornerNilpotentPart Q n r c * CornerNilpotentPart Q n r c₂ = 0 :=
  mul_zero_of _ _ (fun s => s.val = j - 1 + r - n + 1) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)) (by intros; simp only [SectionLowerLeftBlock, SectionStrictUpperPart, SectionUpperRightBlock, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega))
theorem cornerBlock_mul_cornerBlock_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : CornerNilpotentPart Q n r c * (CornerNilpotentPart Q n r c₂ * M) = 0 :=
  by rw [← Matrix.mul_assoc, cornerBlock_mul_cornerBlock Q h2r hr0 hrj hjn hnj, Matrix.zero_mul]

theorem cornerBlock_mul_column_mul (M : Matrix (Fin n) (Fin n) Q.x.K) : CornerNilpotentPart Q n r c * (NCm Q n r j (-(cHat Q r c)) * M) = 0 :=
  mul_zero_of' _ _ (NbN Q c) M
end

end ArtinGaloisProofs.ColumnMoveIntegrability
