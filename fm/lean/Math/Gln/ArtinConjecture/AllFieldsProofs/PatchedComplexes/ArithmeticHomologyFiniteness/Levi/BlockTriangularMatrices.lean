import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
open Matrix

variable {N : ℕ} {C : Type} [LinearOrder C] [Fintype C] (b : Fin N → C)

def IsBlockUpperTriangular {A : Type} [Zero A] (m : Matrix (Fin N) (Fin N) A) : Prop := ∀ j l, b l < b j → m j l = 0

variable {A : Type} [CommRing A]

theorem isBlockUpperTriangular_one : IsBlockUpperTriangular b (1 : Matrix (Fin N) (Fin N) A) := fun j l h =>
  Matrix.one_apply_ne fun e => lt_irrefl (b l) (by rw [e] at h; exact h)

theorem IsBlockUpperTriangular.mul {m m' : Matrix (Fin N) (Fin N) A} (hm : IsBlockUpperTriangular b m) (hm' : IsBlockUpperTriangular b m') : IsBlockUpperTriangular b (m * m') := by
  intro j l h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge (b i) (b j) with hi | hi
  · rw [hm j i hi, zero_mul]
  · rw [hm' i l (lt_of_lt_of_le h hi), mul_zero]

def BU (A : Type) [CommRing A] : Subgroup (GL (Fin N) A) where
  carrier := {x | IsBlockUpperTriangular b x.val ∧ IsBlockUpperTriangular b (x⁻¹).val}
  one_mem' := ⟨by simpa using isBlockUpperTriangular_one (A := A) b, by simpa using isBlockUpperTriangular_one (A := A) b⟩
  mul_mem' := fun {x y} hx hy => ⟨by simpa using hx.1.mul b hy.1, by simpa [_root_.mul_inv_rev] using hy.2.mul b hx.2⟩
  inv_mem' := fun {x} hx => ⟨hx.2, by simpa using hx.1⟩

abbrev blk (c : C) := {j : Fin N // b j = c}

def diagonalBlock₃ (c : C) (m : Matrix (Fin N) (Fin N) A) : Matrix (blk b c) (blk b c) A := m.submatrix Subtype.val Subtype.val

theorem diagonalBlock_one₂ (c : C) : diagonalBlock₃ b c (1 : Matrix (Fin N) (Fin N) A) = 1 :=
  Matrix.submatrix_one _ Subtype.val_injective

theorem diagonalBlock_mul₂ (c : C) {m m' : Matrix (Fin N) (Fin N) A} (hm : IsBlockUpperTriangular b m) (hm' : IsBlockUpperTriangular b m') :
    diagonalBlock₃ b c (m * m') = diagonalBlock₃ b c m * diagonalBlock₃ b c m' := by
  ext ⟨j, hj⟩ ⟨l, hl⟩
  simp only [diagonalBlock₃, submatrix_apply, mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => b i = c)]
  have z : ∑ i : {i // ¬ b i = c}, m j i * m' i l = 0 := by
    refine Finset.sum_eq_zero fun ⟨i, hi⟩ _ => ?_
    rcases lt_or_gt_of_ne hi with h | h
    · rw [hm j i (by rw [hj]; exact h), zero_mul]
    · rw [hm' i l (by rw [hl]; exact h), mul_zero]
  rw [z, add_zero]

def DiagonalBlockHom (c : C) : BU b A →* GL (blk b c) A where
  toFun x := ⟨diagonalBlock₃ b c x.1.val, diagonalBlock₃ b c (x.1⁻¹).val,
    by rw [← diagonalBlock_mul₂ b c x.2.1 x.2.2, Units.mul_inv, diagonalBlock_one₂],
    by rw [← diagonalBlock_mul₂ b c x.2.2 x.2.1, Units.inv_mul, diagonalBlock_one₂]⟩
  map_one' := Units.ext (by simp [diagonalBlock_one₂])
  map_mul' x y := Units.ext (by simpa using diagonalBlock_mul₂ b c x.2.1 y.2.1)

theorem diagonalBlock_val_apply (c : C) (x : BU b A) (j l : blk b c) : (DiagonalBlockHom b c x).val j l = x.1.val j.1 l.1 := rfl

def Lev : BU b A →* (∀ c, GL (blk b c) A) := MonoidHom.pi fun c => DiagonalBlockHom b c

theorem map_mem_blockUpperTriangular {A' : Type} [CommRing A'] (f : A →+* A') {x : GL (Fin N) A} (hx : x ∈ BU b A) :
    Matrix.GeneralLinearGroup.map f x ∈ BU b A' :=
  ⟨fun j l h => by simp [hx.1 j l h], fun j l h => by
    rw [← map_inv]; show f ((x⁻¹).val j l) = 0; rw [hx.2 j l h, map_zero]⟩

theorem diagonalBlock_map {A' : Type} [CommRing A'] (f : A →+* A') (c : C) (x : BU b A) :
    DiagonalBlockHom b c ⟨Matrix.GeneralLinearGroup.map f x.1, map_mem_blockUpperTriangular b f x.2⟩ = Matrix.GeneralLinearGroup.map f (DiagonalBlockHom b c x) :=
  Units.ext (Matrix.ext fun j l => by simp [diagonalBlock_val_apply])

def blockDiagonalOfBlocks (y : ∀ c, Matrix (blk b c) (blk b c) A) : Matrix (Fin N) (Fin N) A :=
  Matrix.reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv b) (Matrix.blockDiagonal' y)

theorem cast_blk_val {c c' : C} (e : c = c') (x : blk b c) : (cast (congrArg (blk b) e) x).1 = x.1 := by
  subst e; rfl

theorem blockDiagonalMatrix_apply (y : ∀ c, Matrix (blk b c) (blk b c) A) (j l : Fin N) :
    blockDiagonalOfBlocks b y j l = if h : b l = b j then y (b j) ⟨j, rfl⟩ ⟨l, h⟩ else 0 := by
  have e : ∀ i, (Equiv.sigmaFiberEquiv b).symm i = ⟨b i, ⟨i, rfl⟩⟩ := fun i => rfl
  simp only [blockDiagonalOfBlocks, reindex_apply, submatrix_apply, blockDiagonal'_apply, e]
  by_cases h : b l = b j
  · rw [dif_pos h.symm, dif_pos h]
    congr 1
    exact Subtype.ext (cast_blk_val b h _)
  · rw [dif_neg (Ne.symm h), dif_neg h]

def blockDiagonalMatrixRingHom (A : Type) [CommRing A] : (∀ c, Matrix (blk b c) (blk b c) A) →+* Matrix (Fin N) (Fin N) A :=
  (Matrix.reindexAlgEquiv A A (Equiv.sigmaFiberEquiv b)).toRingHom.comp (Matrix.blockDiagonal'RingHom (blk b) A)

def iota (A : Type) [CommRing A] : (∀ c, GL (blk b c) A) →* GL (Fin N) A :=
  (Units.map (blockDiagonalMatrixRingHom b A).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

theorem iota_val (y : ∀ c, GL (blk b c) A) (j l : Fin N) :
    (iota b A y).val j l = if h : b l = b j then (y (b j)).val ⟨j, rfl⟩ ⟨l, h⟩ else 0 :=
  blockDiagonalMatrix_apply b (fun c => (y c).val) j l

theorem iota_ne (y : ∀ c, GL (blk b c) A) {j l : Fin N} (h : b j ≠ b l) : (iota b A y).val j l = 0 := by
  rw [iota_val, dif_neg (Ne.symm h)]

theorem iota_mem_blockUpperTriangular (y : ∀ c, GL (blk b c) A) : iota b A y ∈ BU b A :=
  ⟨fun j l h => iota_ne b y (ne_of_gt h), fun j l h => by
    rw [← map_inv]; exact iota_ne b y⁻¹ (ne_of_gt h)⟩

theorem Lev_iota (y : ∀ c, GL (blk b c) A) : Lev b ⟨iota b A y, iota_mem_blockUpperTriangular b y⟩ = y := by
  funext c
  refine Units.ext (Matrix.ext fun ⟨j, hj⟩ ⟨l, hl⟩ => ?_)
  subst hj
  show (iota b A y).val j l = _
  rw [iota_val, dif_pos hl]

theorem iota_map {A' : Type} [CommRing A'] (f : A →+* A') (y : ∀ c, GL (blk b c) A) :
    Matrix.GeneralLinearGroup.map f (iota b A y) = iota b A' (fun c => Matrix.GeneralLinearGroup.map f (y c)) := by
  refine Units.ext (Matrix.ext fun j l => ?_)
  show f ((iota b A y).val j l) = (iota b A' _).val j l
  rw [iota_val, iota_val]
  split_ifs
  · rfl
  · exact map_zero f

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
