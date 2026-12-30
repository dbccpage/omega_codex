import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.CosetRepresentatives
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
open IsDedekindDomain NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.LeviSphericalCartan
open ArtinGaloisProofs.DoubleCosetLeftReps

section blk
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop)

def IsBlockDiagonalSplit {R : Type} [Zero R] (A : Matrix ι ι R) : Prop := ∀ i j, (P i ↔ ¬ P j) → A i j = 0

variable {P} {R : Type} [CommRing R]

lemma bd_mul {A B : Matrix ι ι R} (hA : IsBlockDiagonalSplit P A) (hB : IsBlockDiagonalSplit P B) : IsBlockDiagonalSplit P (A * B) := by
  intro i j h
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (P i ↔ ¬ P l)
  · rw [hA i l hl, zero_mul]
  · rw [hB l j (by tauto), mul_zero]

lemma bd_one : IsBlockDiagonalSplit P (1 : Matrix ι ι R) := by
  intro i j h
  rw [one_apply_ne]
  rintro rfl
  tauto

lemma bd_tr {A : Matrix ι ι R} (hA : IsBlockDiagonalSplit P A) : IsBlockDiagonalSplit P Aᵀ := fun i j h => hA j i (by tauto)

lemma bd_inv {A B : Matrix ι ι R} (h : A * B = 1) (hA : IsBlockDiagonalSplit P A) : IsBlockDiagonalSplit P B := by
  let bp : Matrix ι ι R := fun i j => if (P i ↔ P j) then B i j else 0
  have h1 : A * bp = 1 := by
    ext i j
    rw [mul_apply]
    by_cases hij : (P i ↔ P j)
    · rw [← h, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : (P l ↔ P j)
      · simp only [bp, if_pos hl]
      · simp only [bp, if_neg hl, mul_zero]
        rw [hA i l (by tauto), zero_mul]
    · rw [one_apply_ne (by rintro rfl; exact hij Iff.rfl)]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : (P l ↔ P j)
      · rw [hA i l (by tauto), zero_mul]
      · simp only [bp, if_neg hl, mul_zero]
  have h2 : B * A = 1 := _root_.mul_eq_one_comm.1 h
  have h3 : bp = B := by
    calc bp = (B * A) * bp := by rw [h2, Matrix.one_mul]
      _ = B * (A * bp) := by rw [Matrix.mul_assoc]
      _ = B := by rw [h1, Matrix.mul_one]
  intro i j hij
  rw [← h3]
  simp only [bp]
  rw [if_neg (by tauto)]

lemma sub_mul_sub (Q : ι → Prop) [DecidablePred Q] (A B : Matrix ι ι R)
    (hA : ∀ (i : {a // Q a}) (l : ι), ¬ Q l → A i l = 0) :
    A.submatrix (Subtype.val : {a // Q a} → ι) (Subtype.val : {a // Q a} → ι) *
      B.submatrix (Subtype.val : {a // Q a} → ι) (Subtype.val : {a // Q a} → ι) =
      (A * B).submatrix (Subtype.val : {a // Q a} → ι) (Subtype.val : {a // Q a} → ι) := by
  ext i j
  simp only [mul_apply, submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype Q (fun l => A i l * B l j)]
  have : ∑ l : {a // ¬ Q a}, A i l * B l j = 0 := Finset.sum_eq_zero fun l _ => by rw [hA i l l.2, zero_mul]
  rw [this, add_zero]

end blk

section mat
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

def IsIntegralLocalMatrix₃ {ι : Type} (U : Matrix ι ι (v.adicCompletion K)) : Prop := ∀ i j, U i j ∈ v.adicCompletionIntegers K

variable {v}

lemma exists_integral_units_transpose_eq_mul {ι : Type} [Fintype ι] [DecidableEq ι] (Z Zi : Matrix ι ι (v.adicCompletion K)) (h : Z * Zi = 1) :
    ∃ U Ui U' U'i : Matrix ι ι (v.adicCompletion K), IsIntegralLocalMatrix₃ v U ∧ IsIntegralLocalMatrix₃ v Ui ∧ IsIntegralLocalMatrix₃ v U' ∧ IsIntegralLocalMatrix₃ v U'i ∧
      U * Ui = 1 ∧ U' * U'i = 1 ∧ Zᵀ = U * Z * U' := by
  let e := Fintype.equivFin ι
  have h1 : Z.submatrix e.symm e.symm * Zi.submatrix e.symm e.symm = 1 := by
    rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]
  let z : GL (Fin (Fintype.card ι)) (v.adicCompletion K) :=
    ⟨Z.submatrix e.symm e.symm, Zi.submatrix e.symm e.symm, h1, _root_.mul_eq_one_comm.1 h1⟩
  obtain ⟨k, hk, k', hk', hz⟩ := cartan_transpose_mem_doubleCoset₃ z
  have hv : (Z.submatrix e.symm e.symm)ᵀ = k.val * Z.submatrix e.symm e.symm * k'.val := by
    have := congrArg Units.val hz
    rw [Units.val_mul, Units.val_mul] at this
    exact this
  refine ⟨k.val.submatrix e e, (k⁻¹).val.submatrix e e, k'.val.submatrix e e, (k'⁻¹).val.submatrix e e,
    fun i j => hk.1 _ _, fun i j => hk.2 _ _, fun i j => hk'.1 _ _, fun i j => hk'.2 _ _, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]
  · have hZ : Z = (Z.submatrix e.symm e.symm).submatrix e e := by
      ext i j; simp
    have e2 : k.val.submatrix e e * (Z.submatrix e.symm e.symm).submatrix e e * k'.val.submatrix e e =
        (k.val * Z.submatrix e.symm e.symm * k'.val).submatrix e e := by
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [← hZ] at e2
    rw [e2, ← hv]
    ext i j; simp

lemma exists_integral_block_units_transpose_eq_mul {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
    (A Ai : Matrix ι ι (v.adicCompletion K)) (h : A * Ai = 1) (hA : IsBlockDiagonalSplit P A) :
    ∃ U Ui U' U'i : Matrix ι ι (v.adicCompletion K), IsIntegralLocalMatrix₃ v U ∧ IsIntegralLocalMatrix₃ v Ui ∧ IsIntegralLocalMatrix₃ v U' ∧ IsIntegralLocalMatrix₃ v U'i ∧
      IsBlockDiagonalSplit P U ∧ IsBlockDiagonalSplit P Ui ∧ IsBlockDiagonalSplit P U' ∧ IsBlockDiagonalSplit P U'i ∧ U * Ui = 1 ∧ U' * U'i = 1 ∧ Aᵀ = U * A * U' := by
  let blk : Matrix {a // P a} {a // P a} (v.adicCompletion K) →
      Matrix {a // ¬ P a} {a // ¬ P a} (v.adicCompletion K) → Matrix ι ι (v.adicCompletion K) :=
    fun M1 M2 => (fromBlocks M1 0 0 M2).submatrix (Equiv.sumCompl P).symm (Equiv.sumCompl P).symm
  have blk_mul : ∀ M1 M2 N1 N2, blk M1 M2 * blk N1 N2 = blk (M1 * N1) (M2 * N2) := by
    intro M1 M2 N1 N2
    simp only [blk]
    rw [Matrix.submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have blk_one : blk 1 1 = 1 := by
    simp only [blk]; rw [fromBlocks_one, Matrix.submatrix_one_equiv]
  have blk_tr : ∀ M1 M2, (blk M1 M2)ᵀ = blk M1ᵀ M2ᵀ := by
    intro M1 M2; simp only [blk]; rw [transpose_submatrix, fromBlocks_transpose]; simp only [transpose_zero]
  have blk_int : ∀ M1 M2, IsIntegralLocalMatrix₃ v M1 → IsIntegralLocalMatrix₃ v M2 → IsIntegralLocalMatrix₃ v (blk M1 M2) := by
    intro M1 M2 h1 h2 i j
    simp only [blk, submatrix_apply]
    generalize (Equiv.sumCompl P).symm i = x
    generalize (Equiv.sumCompl P).symm j = y
    rcases x with a | a <;> rcases y with b | b
    · simpa using h1 a b
    · simp [zero_mem]
    · simp [zero_mem]
    · simpa using h2 a b
  have blk_bd : ∀ M1 M2, IsBlockDiagonalSplit P (blk M1 M2) := by
    intro M1 M2 i j hij
    simp only [blk, submatrix_apply]
    by_cases hi : P i
    · have hj : ¬ P j := hij.1 hi
      rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCompl_symm_apply_of_neg hj]; rfl
    · have hj : P j := by by_contra hj; exact hi (hij.2 hj)
      rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCompl_symm_apply_of_pos hj]; rfl
  let A1 := A.submatrix (Subtype.val : {a // P a} → ι) (Subtype.val : {a // P a} → ι)
  let A1i := Ai.submatrix (Subtype.val : {a // P a} → ι) (Subtype.val : {a // P a} → ι)
  let A2 := A.submatrix (Subtype.val : {a // ¬ P a} → ι) (Subtype.val : {a // ¬ P a} → ι)
  let A2i := Ai.submatrix (Subtype.val : {a // ¬ P a} → ι) (Subtype.val : {a // ¬ P a} → ι)
  have h1 : A1 * A1i = 1 := by
    rw [sub_mul_sub P A Ai (fun i l hl => hA i l (by have := i.2; tauto)), h,
      submatrix_one _ Subtype.val_injective]
  have h2 : A2 * A2i = 1 := by
    rw [sub_mul_sub (fun a => ¬ P a) A Ai (fun i l hl => hA i l (by have := i.2; tauto)), h,
      submatrix_one _ Subtype.val_injective]
  have hAe : A = blk A1 A2 := by
    refine Matrix.ext fun i j => ?_
    simp only [blk, submatrix_apply]
    by_cases hi : P i <;> by_cases hj : P j
    · rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCompl_symm_apply_of_pos hj]; rfl
    · rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCompl_symm_apply_of_neg hj]; rw [hA i j (by tauto)]; rfl
    · rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCompl_symm_apply_of_pos hj]; rw [hA i j (by tauto)]; rfl
    · rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCompl_symm_apply_of_neg hj]; rfl
  obtain ⟨U1, U1i, V1, V1i, i1, i2, i3, i4, e1, e2, t1⟩ := exists_integral_units_transpose_eq_mul A1 A1i h1
  obtain ⟨U2, U2i, V2, V2i, j1, j2, j3, j4, f1, f2, t2⟩ := exists_integral_units_transpose_eq_mul A2 A2i h2
  refine ⟨blk U1 U2, blk U1i U2i, blk V1 V2, blk V1i V2i, blk_int _ _ i1 j1, blk_int _ _ i2 j2,
    blk_int _ _ i3 j3, blk_int _ _ i4 j4, blk_bd _ _, blk_bd _ _, blk_bd _ _, blk_bd _ _, ?_, ?_, ?_⟩
  · rw [blk_mul, e1, f1, blk_one]
  · rw [blk_mul, e2, f2, blk_one]
  · rw [hAe, blk_tr, blk_mul, blk_mul, ← t1, ← t2]

end mat
end ArtinGaloisProofs.LeviSphericalCartan
