import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.IwasawaCorrection
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

section
variable {n r j L : ℕ}
variable (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)

theorem Yf_apply_eq_ite_of_lt_or_lt (a b : Fin n) (h : a.val < r ∨ b.val < r) : SectionSubLowerPart Q X yd yk a b = if a = b then 1 else 0 := by
  have := uJ_sub_one_sub_low_apply_eq_zero Q X yd yk a b h.symm
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply] at this
  simp only [SectionSubLowerPart, Matrix.sub_apply]
  linear_combination this

theorem Yf_apply_eq_Yk_of_le_row (hrj : r + 1 < j) (hL : n < j + r) (h2r : 2 * r < n) (a b : Fin n) (ha : j - 1 ≤ a.val) : SectionSubLowerPart Q X yd yk a b = SectionLowerRowEntry Q yk a b := by
  simp only [SectionSubLowerPart, QL.uJ, Low, SectionLowerRowEntry, Matrix.sub_apply, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp | rfl | (simp_all [Fin.ext_iff]) | skip

theorem Yf_apply_middle_rows (hrj : r + 1 < j) (a b : Fin n) (h1 : r ≤ a.val) (h2 : a.val < j - 1) (h3 : a.val < b.val) :
    SectionSubLowerPart Q X yd yk a b = Q.δv * Q.e.f (yd ⟨(⟨a.val - r, by omega⟩, ⟨b.val - r, by omega⟩),
      by simp only [Fin.lt_def]; omega, fun h => by dsimp only at h; omega⟩) := by
  simp only [SectionSubLowerPart, QL.uJ, Low, Matrix.sub_apply, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp | rfl | skip

theorem Yf_eq_zero_below_diagonal (a b : Fin n) (h : b.val < a.val) : SectionSubLowerPart Q X yd yk a b = 0 := by
  simp only [SectionSubLowerPart, QL.uJ, Low, Matrix.sub_apply, of_apply]
  split_ifs <;> first | (exfalso; subst_vars; omega) | (exfalso; omega) | simp | (exfalso; simp_all [Fin.ext_iff]; omega)

theorem sectionSubLowerPart_sub_one_apply_eq_zero (a b : Fin n) (h : a.val < r ∨ b.val < r) : (SectionSubLowerPart Q X yd yk - 1) a b = 0 := by
  rw [Matrix.sub_apply, Yf_apply_eq_ite_of_lt_or_lt Q X yd yk a b h, Matrix.one_apply]; simp

theorem partialColumnMatrix_mul_low (cc : Fin L → Q.y.K) : PartialColumnMatrix Q n j L cc * Low Q n r (j - 1) X = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [PartialColumnMatrix, Low, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Zc_mul_nZ_sub_one (hrj : r + 1 < j) (cc : Fin L → Q.y.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    PartialColumnMatrix Q n j L cc * (Q.nZ n r (j - 1) z - 1) = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [PartialColumnMatrix, QL.nZ, of_apply, Matrix.sub_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; omega) | simp | (exfalso; simp_all [Fin.ext_iff]; omega)

theorem Yf_sub_one_mul_nZ_sub_one (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    (SectionSubLowerPart Q X yd yk - 1) * (Q.nZ n r (j - 1) z - 1) = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < r
  · rw [sectionSubLowerPart_sub_one_apply_eq_zero Q X yd yk a t (Or.inr ht), zero_mul]
  · simp only [QL.nZ, of_apply, Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> first | (exfalso; omega) | simp

theorem Yf_sub_one_mul_Zc (hLr : L < r) (cc : Fin L → Q.y.K) : (SectionSubLowerPart Q X yd yk - 1) * PartialColumnMatrix Q n j L cc = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < r
  · rw [sectionSubLowerPart_sub_one_apply_eq_zero Q X yd yk a t (Or.inr ht), zero_mul]
  · simp only [PartialColumnMatrix, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlock_mul_sectionSubLowerPart_sub_one (Y : Fin (n - r) → Fin r → Q.y.K) : LowerBlock Q n r Y * (SectionSubLowerPart Q X yd yk - 1) = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < r
  · rw [sectionSubLowerPart_sub_one_apply_eq_zero Q X yd yk t b (Or.inl ht), mul_zero]
  · simp only [LowerBlock, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp

theorem Ry_mul_Yf_sub_one (hLr : L < r) (y : Fin L → Q.y.K) : PartialRowMatrix Q n j L y * (SectionSubLowerPart Q X yd yk - 1) = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < r
  · rw [sectionSubLowerPart_sub_one_apply_eq_zero Q X yd yk t b (Or.inl ht), mul_zero]
  · simp only [PartialRowMatrix, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp

theorem Nm_mul_Nm (cc : Fin L → Q.y.K) (X' : Fin (j - 1 - r) × Fin r → Q.y.K) : IwasawaCorrectionMatrix Q X cc yk * IwasawaCorrectionMatrix Q X' cc yk = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [IwasawaCorrectionMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Nm_mul_low (cc : Fin L → Q.y.K) : IwasawaCorrectionMatrix Q X cc yk * Low Q n r (j - 1) X = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [IwasawaCorrectionMatrix, Low, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlock_mul_Nm (cc : Fin L → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) : LowerBlock Q n r Y * IwasawaCorrectionMatrix Q X cc yk = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [IwasawaCorrectionMatrix, LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem partialRowMatrix_mul_Nm (hLr : L < r) (cc y : Fin L → Q.y.K) : PartialRowMatrix Q n j L y * IwasawaCorrectionMatrix Q X cc yk = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [IwasawaCorrectionMatrix, PartialRowMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Nm_mul_partialRowMatrix (cc y : Fin L → Q.y.K) : IwasawaCorrectionMatrix Q X cc yk * PartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [IwasawaCorrectionMatrix, PartialRowMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem barM_Nm (cc : Fin L → Q.y.K) : Q.entrywiseConjugate (IwasawaCorrectionMatrix Q X cc yk) = IwasawaCorrectionMatrix Q X cc yk := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, IwasawaCorrectionMatrix, of_apply]
  split_ifs <;> simp [fixF]

end
end ArtinGaloisProofs.LeftColumnCoordinates
