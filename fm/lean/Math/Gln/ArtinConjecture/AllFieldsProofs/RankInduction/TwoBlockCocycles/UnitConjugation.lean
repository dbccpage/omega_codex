import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.ModuleCoordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {R : Type} [CommRing R]

abbrev E0 (C : Cut n) : Fin (n + 1) := (j0 C).castSucc
abbrev E1 (C : Cut n) : Fin (n + 1) := (j0 C).succ

theorem superdiag_eq_zero_of_isUpperOffBlock {Y : Mat n R} (hY : IsUpperOffBlock C.edge Y) (j : Fin n) (hj : j ≠ j0 C) : Y j.castSucc j.succ = 0 :=
  hY _ _ fun h => hj (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at h; simp only [j0]; omega))
theorem subdiag_eq_zero_of_isLowerOffBlock {Y : Mat n R} (hY : IsLowerOffBlock C.edge Y) (j : Fin n) (hj : j ≠ j0 C) : Y j.succ j.castSucc = 0 :=
  hY _ _ fun h => hj (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at h; simp only [j0]; omega))

theorem single_j0 (f : Fin n → R) (hf : ∀ j, j ≠ j0 C → f j = 0) : f = Pi.single (j0 C) (f (j0 C)) := by
  funext j
  by_cases hj : j = j0 C
  · subst hj; simp
  · rw [hf j hj, Pi.single_apply, if_neg hj]

theorem adP (x' x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsUpperOffBlock C.edge Y) :
    ((x' * (ofX Y).1 * x, (ofX Y).2) : MatrixVectorAlgebra n R × R) =
      ofX (Up x' * Y * Up x) + (x'.y (E1 C) (E0 C) * Y (E0 C) (E1 C) * x.y (E1 C) (E1 C)) • edgeElement C R := by
  refine Prod.ext (MatrixVectorAlgebra.ext ?_ fun j => ?_) (by simp [ofX, edgeElement])
  · simp [ofX, edgeElement, mul_mk_mul_of_isUpperOffBlock x' x hY]
  · simp only [ofX, edgeElement, mul_mk_mul_of_isUpperOffBlock x' x hY, Prod.fst_add, Prod.smul_fst, MatrixVectorAlgebra.add_u, MatrixVectorAlgebra.smul_u, MatrixVectorAlgebra.mk_u, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_add]
    by_cases hj : j = j0 C
    · subst hj; simp
    · rw [superdiag_eq_zero_of_isUpperOffBlock hY j hj, Pi.single_apply, if_neg hj]; ring

theorem adM (x' x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock C.edge Y) :
    ((x' * (ofX Y).1 * x, (ofX Y).2) : MatrixVectorAlgebra n R × R) =
      ofX (Lo x' * Y * Lo x) + (x'.y (E1 C) (E1 C) * Y (E1 C) (E0 C) * x.y (E0 C) (E1 C)) • edgeElement C R := by
  refine Prod.ext (MatrixVectorAlgebra.ext ?_ fun j => ?_) (by simp [ofX, edgeElement])
  · simp [ofX, edgeElement, mul_mk_mul_of_isLowerOffBlock x' x hY]
  · simp only [ofX, edgeElement, mul_mk_mul_of_isLowerOffBlock x' x hY, Prod.fst_add, Prod.smul_fst, MatrixVectorAlgebra.add_u, MatrixVectorAlgebra.smul_u, MatrixVectorAlgebra.mk_u, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_add]
    by_cases hj : j = j0 C
    · subst hj; simp
    · rw [subdiag_eq_zero_of_isLowerOffBlock hY j hj, Pi.single_apply, if_neg hj]; ring

theorem adZ (x' x : MatrixVectorAlgebra n R) (h : x'.y (E1 C) (E1 C) * x.y (E1 C) (E1 C) = 1) :
    ((x' * (edgeElement C R).1 * x, (edgeElement C R).2) : MatrixVectorAlgebra n R × R) = edgeElement C R := by
  refine Prod.ext (MatrixVectorAlgebra.ext ?_ fun j => ?_) rfl
  · simp [edgeElement, mul_mk_zero_mul]
  · simp only [edgeElement, mul_mk_zero_mul, MatrixVectorAlgebra.mk_u, Pi.single_apply]
    by_cases hj : j = j0 C
    · subst hj; simpa using h
    · simp [hj]

theorem εT_conj (x' x : MatrixVectorAlgebra n R) (hx : x' * x = 1) :
    x' * MatrixVectorAlgebra.mk (εT C) 0 * x - MatrixVectorAlgebra.mk (εT C) 0 = (sg C : R) • MatrixVectorAlgebra.mk (Lo x' * lowerOffBlockPart C.edge x.y - Up x' * upperOffBlockPart C.edge x.y)
      (fun j => -(x'.y j.succ j.castSucc * upperOffBlockPart C.edge x.y j.castSucc j.succ)) := by
  unfold εT sg
  cases C.first
  · have h1 : MatrixVectorAlgebra.mk (1 - εH C.edge : Mat n R) 0 = 1 - MatrixVectorAlgebra.mk (εH C.edge) 0 := MatrixVectorAlgebra.ext (by simp) fun j => by simp
    simp only [Bool.false_eq_true, if_false, h1]
    rw [← conjεH x' x hx, mul_sub, sub_mul, mul_one, hx, neg_smul, one_smul]
    abel
  · simp only [if_true, one_smul]
    exact conjεH x' x hx

theorem adU (x' x : MatrixVectorAlgebra n R) (hx : x' * x = 1) :
    ((x' * (uT C R).1 * x, (uT C R).2) : MatrixVectorAlgebra n R × R) = uT C R + (sg C : R) • (ofX (Lo x' * lowerOffBlockPart C.edge x.y)
      - ofX (Up x' * upperOffBlockPart C.edge x.y) - (x'.y (E1 C) (E0 C) * x.y (E0 C) (E1 C)) • edgeElement C R) := by
  have key := εT_conj (C := C) x' x hx
  have hu : (fun j : Fin n => -(x'.y j.succ j.castSucc * upperOffBlockPart C.edge x.y j.castSucc j.succ)) =
      -(x'.y (E1 C) (E0 C) * x.y (E0 C) (E1 C)) • Pi.single (j0 C) (1 : R) := by
    funext j
    by_cases hj : j = j0 C
    · subst hj
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, upperOffBlockPart, of_apply]
      rw [if_pos (by simp [j0])]
    · rw [superdiag_eq_zero_of_isUpperOffBlock (isUpperOffBlock_upperOffBlockPart _) j hj]; simp [Pi.single_apply, hj]
  rw [hu] at key
  refine Prod.ext ?_ (by simp [uT, ofX, edgeElement])
  have : x' * MatrixVectorAlgebra.mk (εT C) 0 * x = MatrixVectorAlgebra.mk (εT C) 0 + (sg C : R) • MatrixVectorAlgebra.mk (Lo x' * lowerOffBlockPart C.edge x.y - Up x' * upperOffBlockPart C.edge x.y)
      (-(x'.y (E1 C) (E0 C) * x.y (E0 C) (E1 C)) • Pi.single (j0 C) (1 : R)) := by rw [← key]; abel
  show x' * MatrixVectorAlgebra.mk (εT C) 0 * x = _
  rw [this]
  refine MatrixVectorAlgebra.ext ?_ fun j => ?_
  · simp [uT, ofX, edgeElement]
  · simp [uT, ofX, edgeElement]

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
