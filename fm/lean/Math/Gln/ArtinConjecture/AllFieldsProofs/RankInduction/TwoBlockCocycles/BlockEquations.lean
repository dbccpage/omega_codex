import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.BlockEquationMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ : Type} [Field k] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)

theorem diag_conj_apply (a b : Fin (n + 1) → k) (P : Mat n k) (i l : Fin (n + 1)) :
    (diagonal a * P * diagonal b) i l = a i * P i l * b l := by
  rw [mul_diagonal, diagonal_mul]

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
include hγ hind

theorem hP_of (h : Γ) (m : ℕ) {P : Mat n k} (hP : IsUpperOffBlock C.edge P)
    (hv : upperOffBlockVec C.edge (Up (X h⁻¹) * P * Up (X h)) - (fun r => ((X γ).y r.1.1 r.1.1 / (X γ).y r.1.2 r.1.2) ^ m * upperOffBlockVec C.edge P r)
      = upperOffBlockVec C.edge ((sg C : k) • (Up (X h⁻¹) * upperOffBlockPart C.edge (X h).y))) :
    Up (X (h * γ ^ m)⁻¹) * P * Up (X (h * γ ^ m)) - (sg C : k) • (Up (X (h * γ ^ m)⁻¹) * upperOffBlockPart C.edge (X (h * γ ^ m)).y) = P := by
  set D := Up (X (γ ^ m)) with hD
  set D' := Up (X (γ ^ m)⁻¹) with hD'
  have hDD' : D * D' = 1 := Up_mul_inv X _
  have hD'D : D' * D = 1 := Up_inv_mul X _
  have e1 : Up (X (h * γ ^ m)⁻¹) = D' * Up (X h⁻¹) := by rw [_root_.mul_inv_rev, map_mul, Up_mul]
  have e2 : Up (X (h * γ ^ m)) = Up (X h) * D := by rw [map_mul, Up_mul]
  have e3 : upperOffBlockPart C.edge (X (h * γ ^ m)).y = upperOffBlockPart C.edge (X h).y * D := by
    rw [map_mul, upperOffBlockPart_mul, upperOffBlockPart_pow_eq_zero X γ hγ, Matrix.mul_zero, zero_add]
  have hL : IsUpperOffBlock C.edge (Up (X h⁻¹) * P * Up (X h) - (sg C : k) • (Up (X h⁻¹) * upperOffBlockPart C.edge (X h).y)) := by
    intro i l hil
    rw [Matrix.sub_apply, Matrix.smul_apply, isUpperOffBlock_mul_upper _ (isUpperOffBlock_upper_mul _ hP) i l hil, isUpperOffBlock_upper_mul _ (isUpperOffBlock_upperOffBlockPart _) i l hil]
    simp
  have hR : IsUpperOffBlock C.edge (D * P * D') := isUpperOffBlock_mul_upper _ (isUpperOffBlock_upper_mul _ hP)
  have hE : Up (X h⁻¹) * P * Up (X h) - (sg C : k) • (Up (X h⁻¹) * upperOffBlockPart C.edge (X h).y) = D * P * D' := by
    refine eq_of_upperOffBlockVec_eq hL hR ?_
    rw [upperOffBlockVec_sub, ← hv, sub_sub_cancel]
    funext r
    simp only [upperOffBlockVec, hD, hD', Up_γm X γ hγ, Up_γm_inv X γ hγ hind, diag_conj_apply, div_pow]
    ring
  rw [e1, e2, e3]
  calc D' * Up (X h⁻¹) * P * (Up (X h) * D) - (sg C : k) • (D' * Up (X h⁻¹) * (upperOffBlockPart C.edge (X h).y * D))
      = D' * (Up (X h⁻¹) * P * Up (X h) - (sg C : k) • (Up (X h⁻¹) * upperOffBlockPart C.edge (X h).y)) * D := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    _ = P := by rw [hE, ← mul_assoc, ← mul_assoc, hD'D, one_mul, mul_assoc, hD'D, mul_one]

theorem lower_block_equation_of_vec_eq (h : Γ) (m : ℕ) {Q : Mat n k} (hQ : IsLowerOffBlock C.edge Q)
    (hv : lowerOffBlockVec C.edge Q - (fun r => ((X γ).y r.1.1 r.1.1 / (X γ).y r.1.2 r.1.2) ^ m * lowerOffBlockVec C.edge (Lo (X h⁻¹) * Q * Lo (X h)) r)
      = fun r => ((X γ).y r.1.1 r.1.1 / (X γ).y r.1.2 r.1.2) ^ m * lowerOffBlockVec C.edge ((sg C : k) • (Lo (X h⁻¹) * lowerOffBlockPart C.edge (X h).y)) r) :
    Lo (X (h * γ ^ m)⁻¹) * Q * Lo (X (h * γ ^ m)) + (sg C : k) • (Lo (X (h * γ ^ m)⁻¹) * lowerOffBlockPart C.edge (X (h * γ ^ m)).y) = Q := by
  set D := Lo (X (γ ^ m)) with hD
  set D' := Lo (X (γ ^ m)⁻¹) with hD'
  have hDD' : D * D' = 1 := Lo_mul_inv X _
  have hD'D : D' * D = 1 := Lo_inv_mul X _
  have e1 : Lo (X (h * γ ^ m)⁻¹) = D' * Lo (X h⁻¹) := by rw [_root_.mul_inv_rev, map_mul, Lo_mul]
  have e2 : Lo (X (h * γ ^ m)) = Lo (X h) * D := by rw [map_mul, Lo_mul]
  have e3 : lowerOffBlockPart C.edge (X (h * γ ^ m)).y = lowerOffBlockPart C.edge (X h).y * D := by
    rw [map_mul, lowerOffBlockPart_mul, lowerOffBlockPart_pow_eq_zero X γ hγ, Matrix.mul_zero, zero_add]
  have hR : IsLowerOffBlock C.edge (D' * (Lo (X h⁻¹) * Q * Lo (X h) + (sg C : k) • (Lo (X h⁻¹) * lowerOffBlockPart C.edge (X h).y)) * D) := by
    intro i l hil
    rw [hD, hD', Lo_γm X γ hγ, Lo_γm_inv X γ hγ hind, diag_conj_apply, Matrix.add_apply, Matrix.smul_apply,
      isLowerOffBlock_mul_lower _ (isLowerOffBlock_lower_mul _ hQ) i l hil, isLowerOffBlock_lower_mul _ (isLowerOffBlock_lowerOffBlockPart _) i l hil]
    simp
  have hE : Q = D' * (Lo (X h⁻¹) * Q * Lo (X h) + (sg C : k) • (Lo (X h⁻¹) * lowerOffBlockPart C.edge (X h).y)) * D := by
    refine eq_of_lowerOffBlockVec_eq hQ hR ?_
    rw [← sub_eq_zero, ← sub_eq_zero.2 hv]
    funext r
    simp only [lowerOffBlockVec, hD, hD', Lo_γm X γ hγ, Lo_γm_inv X γ hγ hind, diag_conj_apply, div_pow, Pi.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : (X γ).y r.1.1 r.1.1 ^ m ≠ 0 := pow_ne_zero _ (d_ne_zero X γ hind _)
    have h2 : (X γ).y r.1.2 r.1.2 ^ m ≠ 0 := pow_ne_zero _ (d_ne_zero X γ hind _)
    field_simp
    ring
  rw [e1, e2, e3, hE]
  conv_rhs => rw [hE]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
