import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.WeightPolyExponents
open Matrix ArtinAllFields.EF.Op ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors

variable {R : Type} [CommRing R]

theorem tri_apply {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
    (Y : Matrix (Fin a) (Fin b) R) (i j : Fin (a + b)) :
    tri (A, B) Y i j = if hi : (i : ℕ) < a then (if hj : (j : ℕ) < a then A ⟨i, hi⟩ ⟨j, hj⟩ else Y ⟨i, hi⟩ ⟨j - a, by omega⟩)
      else (if hj : (j : ℕ) < a then 0 else B ⟨i - a, by omega⟩ ⟨j - a, by omega⟩) := by
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp [tri, blk]
    | right j => simp [tri, blk]
  | right i => induction j using Fin.addCases with
    | left j => simp [tri, blk]
    | right j => simp [tri, blk]

theorem leadingMinor_lowerUnitriangular_mul {n : ℕ} (L X : Matrix (Fin n) (Fin n) R) (hL : ∀ i j : Fin n, i < j → L i j = 0)
    (hd : ∀ i, L i i = 1) (j : Fin n) : tl j (L * X) = tl j X := by
  unfold tl
  have hs : (L * X).submatrix (Fin.castLE j.2) (Fin.castLE j.2) =
      L.submatrix (Fin.castLE j.2) (Fin.castLE j.2) * X.submatrix (Fin.castLE j.2) (Fin.castLE j.2) := by
    ext r c
    simp only [submatrix_apply, mul_apply]
    symm
    refine (Finset.sum_map Finset.univ (Fin.castLEEmb j.2)
      (fun k => L (Fin.castLE j.2 r) k * X k (Fin.castLE j.2 c))).symm.trans ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have : ¬ (k : ℕ) < j + 1 := fun h => hk (Finset.mem_map.2 ⟨⟨k, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hr : (r : ℕ) < j + 1 := r.2
    rw [hL _ _ (by rw [Fin.lt_def]; simp only [Fin.val_castLE]; omega), zero_mul]
  have h1 : (L.submatrix (Fin.castLE j.2) (Fin.castLE j.2)).det = 1 := by
    rw [det_of_isLowerTriangular]
    · simp [hd]
    · intro r c h
      have h' := h
      simp only [OrderDual.toDual_lt_toDual] at h'
      exact hL _ _ (by rw [Fin.lt_def] at h' ⊢; simpa using h')
  rw [hs, det_mul, h1, one_mul]

theorem leadingMinor_blockDiagonal_castAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) (i : Fin a) :
    tl (Fin.castAdd b i) (tri (A, B) 0) = tl i A := by
  unfold tl
  congr 1
  ext r c
  simp only [submatrix_apply, tri_apply]
  have hr : (r : ℕ) < i + 1 := r.2
  have hc : (c : ℕ) < i + 1 := c.2
  rw [dif_pos (by simp; omega), dif_pos (by simp; omega)]
  rfl

theorem leadingMinor_last_eq_det {n : ℕ} (X : Matrix (Fin n) (Fin n) R) (j : Fin n) (hj : (j : ℕ) + 1 = n) : tl j X = X.det := by
  unfold tl
  have e : (Fin.castLE j.2 : Fin (j + 1) → Fin n) = finCongr hj := funext fun _ => Fin.ext rfl
  rw [e, det_submatrix_equiv_self]

theorem leadingMinor_blockDiagonal_natAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) (i : Fin b) :
    tl (Fin.natAdd a i) (tri (A, B) 0) = A.det * tl i B := by
  unfold tl
  let g : Fin (a + (i + 1)) ≃ Fin a ⊕ Fin (i + 1) := finSumFinEquiv.symm
  have hle : a + ((i : ℕ) + 1) ≤ a + b := by omega
  have key : (tri (A, B) 0).submatrix (Fin.castLE hle) (Fin.castLE hle) =
      (fromBlocks A 0 0 (B.submatrix (Fin.castLE i.2) (Fin.castLE i.2))).submatrix g g := by
    ext r c
    simp only [submatrix_apply, tri_apply]
    induction r using Fin.addCases with
    | left r => induction c using Fin.addCases with
      | left c => simp [g]
      | right c => simp [g]
    | right r => induction c using Fin.addCases with
      | left c => simp [g]
      | right c =>
        simp [g]
        congr 1
  show ((tri (A, B) 0).submatrix (Fin.castLE hle) (Fin.castLE hle)).det = _
  rw [key, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem tri_rev {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    (tri (A, B) 0).submatrix Fin.rev Fin.rev =
      (tri (B.submatrix Fin.rev Fin.rev, A.submatrix Fin.rev Fin.rev) 0).submatrix
        (finCongr (Nat.add_comm a b)) (finCongr (Nat.add_comm a b)) := by
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [submatrix_apply, tri_apply, Fin.val_rev, finCongr_apply, Fin.val_cast, Matrix.zero_apply]
  split_ifs <;> first | rfl | omega | (congr 1 <;> ext <;> simp [Fin.val_rev] <;> omega)

theorem leadingMinor_submatrix_finCongr {m n : ℕ} (h : m = n) (X : Matrix (Fin n) (Fin n) R) (j : Fin m) :
    tl j (X.submatrix (finCongr h) (finCongr h)) = tl (finCongr h j) X := by
  unfold tl
  rw [submatrix_submatrix]
  rfl

end ArtinAllFieldsProofs.DistributionProduct.WeightPolyExponents
