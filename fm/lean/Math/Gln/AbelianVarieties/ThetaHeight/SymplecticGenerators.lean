module

public import Gln.AbelianVarieties.ThetaHeight.ReductionStatements

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ThetaHeightTheory.Fresh

open Matrix

theorem gen_map_intCast_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem gen_map_intCast_zero {n : Type*} :
    (0 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 0 :=
  Matrix.map_zero _ Int.cast_zero

theorem gen_map_intCast_sub {n : Type*} (M N : Matrix n n ℤ) :
    (M - N).map ((↑) : ℤ → ℂ) = M.map (↑) - N.map (↑) :=
  Matrix.map_sub _ Int.cast_sub M N

theorem gen_map_intCast_neg {n : Type*} (M : Matrix n n ℤ) :
    (-M).map ((↑) : ℤ → ℂ) = -M.map (↑) :=
  Matrix.map_neg _ Int.cast_neg M

theorem gen_map_intCast_mul {n : Type*} [Fintype n] (M N : Matrix n n ℤ) :
    (M * N).map ((↑) : ℤ → ℂ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

def genTranslationMatrix (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (single 0 0 k) 0 1

theorem gen_translationMatrix_mem (g : ℕ) (k : ℤ) :
    genTranslationMatrix g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [genTranslationMatrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simp [transpose_single]

theorem translation_holds : Translation := by
  intro g k
  refine ⟨genTranslationMatrix g k, gen_translationMatrix_mem g k, fun τ => ?_⟩
  simp only [act, denom, genTranslationMatrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, gen_map_intCast_one, gen_map_intCast_zero,
    zero_mul, zero_add, one_mul, inv_one, mul_one]
  congr 1
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [single_apply, h]

def genUnimodularMatrix {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

theorem gen_unimodularMatrix_mem {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    genUnimodularMatrix U ∈ symplecticGroup (Fin g) ℤ := by
  rw [genUnimodularMatrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [mul_nonsing_inv U hU]

theorem unimodular_holds : Unimodular := by
  intro g U hU
  refine ⟨genUnimodularMatrix U, gen_unimodularMatrix_mem U hU, fun τ => ?_⟩
  have hinv : (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
    apply inv_eq_left_inv
    rw [← gen_map_intCast_mul, mul_nonsing_inv U hU, gen_map_intCast_one]
  simp only [act, denom, genUnimodularMatrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, gen_map_intCast_zero, zero_mul, zero_add, add_zero, hinv,
    transpose_map]

def genUnitE (g : ℕ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := single 0 0 1

theorem genUnitE_transpose (g : ℕ) : (genUnitE g)ᵀ = genUnitE g := by
  simp [genUnitE, transpose_single]

theorem genUnitE_mul_self (g : ℕ) : genUnitE g * genUnitE g = genUnitE g := by
  simp [genUnitE]

def genInversionMatrix (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - genUnitE g) (-genUnitE g) (genUnitE g) (1 - genUnitE g)

theorem gen_inversionMatrix_mem (g : ℕ) : genInversionMatrix g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  have hE := genUnitE_mul_self g
  rw [genInversionMatrix, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub, transpose_one, transpose_neg, genUnitE_transpose]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, hE] <;> abel

def genInvDenom {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then τ 0 j else (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j

theorem genUnitE_map_eq_single (g : ℕ) : (genUnitE g).map ((↑) : ℤ → ℂ) = single 0 0 1 := by
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [genUnitE, single_apply, h]

theorem gen_denom_inversionMatrix {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    denom (genInversionMatrix g) τ = genInvDenom τ := by
  have h1 : (1 - genUnitE g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [gen_map_intCast_sub, gen_map_intCast_one, genUnitE_map_eq_single]
  rw [denom, genInversionMatrix, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, genUnitE_map_eq_single, h1]
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [genInvDenom]
    · simp [genInvDenom, hj, one_apply_ne' hj, single_apply, Ne.symm hj]
  · simp [genInvDenom, hi, single_mul_apply_of_ne (h := hi), single_apply, Ne.symm hi]

theorem gen_invDenom_det {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : (genInvDenom τ).det = τ 0 0 := by
  have hU : (genInvDenom τ).IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hij' : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
    simp [genInvDenom, hi, one_apply_ne hij']
  rw [det_of_isUpperTriangular hU, Fin.prod_univ_succ]
  simp [genInvDenom, Fin.succ_ne_zero]

theorem gen_one_sub_single_mul_apply {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (i j : Fin (g + 1)) :
    ((1 - single 0 0 1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) * τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j =
      if i = 0 then 0 else τ i j := by
  rw [sub_mul, one_mul, Matrix.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, single_mul_apply_of_ne (h := hi)]

theorem gen_inversion_mul_invDenom {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (h : τ 0 0 ≠ 0) :
    inversion τ * genInvDenom τ =
      (1 - genUnitE g).map ((↑) : ℤ → ℂ) * τ + (-genUnitE g).map ((↑) : ℤ → ℂ) := by
  have h1 : (1 - genUnitE g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [gen_map_intCast_sub, gen_map_intCast_one, genUnitE_map_eq_single]
  have h2 : (-genUnitE g).map ((↑) : ℤ → ℂ) = -single 0 0 1 := by
    rw [gen_map_intCast_neg, genUnitE_map_eq_single]
  rw [h1, h2]
  ext i j
  rw [Matrix.add_apply, gen_one_sub_single_mul_apply, mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [inversion, genInvDenom, Fin.succ_ne_zero]
    field_simp
  · simp [inversion, genInvDenom, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm]
    field_simp
    ring
  · simp [inversion, genInvDenom, Fin.succ_ne_zero, sub_mul, single_apply, (Fin.succ_ne_zero i').symm]
    field_simp
  · simp [inversion, genInvDenom, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm, (Fin.succ_ne_zero i').symm]
    field_simp
    ring

theorem inversion_holds : Inversion := by
  intro g
  refine ⟨genInversionMatrix g, gen_inversionMatrix_mem g, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rw [gen_denom_inversionMatrix, gen_invDenom_det]
  · have hdet : IsUnit (genInvDenom τ).det := by
      rw [gen_invDenom_det]
      exact Ne.isUnit h
    rw [act, gen_denom_inversionMatrix, genInversionMatrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      ← gen_inversion_mul_invDenom τ h]
    exact mul_nonsing_inv_cancel_right _ _ hdet

end ThetaHeightTheory.Fresh
