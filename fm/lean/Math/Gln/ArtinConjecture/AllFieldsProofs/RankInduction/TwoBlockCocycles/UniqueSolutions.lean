import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.BlockEquations
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ : Type} [Field k] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)
variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
include hγ hind

theorem eq_zero_of_upper_homogeneous_eq (h : Γ) (m : ℕ) (hd : ∀ i l, i ≠ l → (X (h * γ ^ m)).y i i ≠ (X (h * γ ^ m)).y l l)
    {P : Mat n k} (hP : IsUpperOffBlock C.edge P)
    (hv : upperOffBlockVec C.edge (Up (X h⁻¹) * P * Up (X h)) = fun r => ((X γ).y r.1.1 r.1.1 / (X γ).y r.1.2 r.1.2) ^ m * upperOffBlockVec C.edge P r) :
    P = 0 := by
  set D := Up (X (γ ^ m)) with hD
  set D' := Up (X (γ ^ m)⁻¹) with hD'
  have hD'D : D' * D = 1 := Up_inv_mul X _
  have hE : Up (X h⁻¹) * P * Up (X h) = D * P * D' := by
    refine eq_of_upperOffBlockVec_eq (isUpperOffBlock_mul_upper _ (isUpperOffBlock_upper_mul _ hP)) (isUpperOffBlock_mul_upper _ (isUpperOffBlock_upper_mul _ hP)) ?_
    rw [hv]; funext r
    simp only [upperOffBlockVec, hD, hD', Up_γm X γ hγ, Up_γm_inv X γ hγ hind, diag_conj_apply, div_pow]
    ring
  set U := Up (X (h * γ ^ m))
  have e1 : Up (X (h * γ ^ m)⁻¹) = D' * Up (X h⁻¹) := by rw [_root_.mul_inv_rev, map_mul, Up_mul]
  have e2 : U = Up (X h) * D := by simp only [U, hD]; rw [map_mul, Up_mul]
  have hfix : Up (X (h * γ ^ m)⁻¹) * P * U = P := by
    rw [e1, e2]
    calc D' * Up (X h⁻¹) * P * (Up (X h) * D) = D' * (Up (X h⁻¹) * P * Up (X h)) * D := by simp only [mul_assoc]
      _ = P := by rw [hE, ← mul_assoc, ← mul_assoc, hD'D, one_mul, mul_assoc, hD'D, mul_one]
  have hcomm : U * P = P * U := by
    calc U * P = U * (Up (X (h * γ ^ m)⁻¹) * P * U) := by rw [hfix]
      _ = P * U := by rw [← mul_assoc, ← mul_assoc, Up_mul_inv, one_mul]
  refine sylvester C.edge U P (fun i l hil => by simp only [U]; rw [Up_apply, if_neg (not_le.2 hil)])
    (fun i l hi hl => by simp only [U]; rw [Up_diag, Up_diag]; exact hd i l (fun h' => by subst h'; omega)) hP hcomm

theorem eq_zero_of_lower_homogeneous_eq (h : Γ) (m : ℕ) (hd : ∀ i l, i ≠ l → (X (h * γ ^ m)).y i i ≠ (X (h * γ ^ m)).y l l)
    {Q : Mat n k} (hQ : IsLowerOffBlock C.edge Q)
    (hv : lowerOffBlockVec C.edge Q = fun r => ((X γ).y r.1.1 r.1.1 / (X γ).y r.1.2 r.1.2) ^ m * lowerOffBlockVec C.edge (Lo (X h⁻¹) * Q * Lo (X h)) r) :
    Q = 0 := by
  set D := Lo (X (γ ^ m)) with hD
  set D' := Lo (X (γ ^ m)⁻¹) with hD'
  have hDD' : D * D' = 1 := Lo_mul_inv X _
  have hE : Q = D' * (Lo (X h⁻¹) * Q * Lo (X h)) * D := by
    refine eq_of_lowerOffBlockVec_eq hQ ?_ ?_
    · intro i l hil
      rw [hD, hD', Lo_γm X γ hγ, Lo_γm_inv X γ hγ hind, diag_conj_apply, isLowerOffBlock_mul_lower _ (isLowerOffBlock_lower_mul _ hQ) i l hil]
      simp
    · rw [hv]; funext r
      simp only [lowerOffBlockVec, hD, hD', Lo_γm X γ hγ, Lo_γm_inv X γ hγ hind, diag_conj_apply, div_pow]
      ring
  set L := Lo (X (h * γ ^ m))
  have e1 : Lo (X (h * γ ^ m)⁻¹) = D' * Lo (X h⁻¹) := by rw [_root_.mul_inv_rev, map_mul, Lo_mul]
  have e2 : L = Lo (X h) * D := by simp only [L, hD]; rw [map_mul, Lo_mul]
  have hfix : Lo (X (h * γ ^ m)⁻¹) * Q * L = Q := by
    rw [e1, e2]; conv_rhs => rw [hE]
    simp only [mul_assoc]
  have hcomm : L * Q = Q * L := by
    calc L * Q = L * (Lo (X (h * γ ^ m)⁻¹) * Q * L) := by rw [hfix]
      _ = Q * L := by rw [← mul_assoc, ← mul_assoc, Lo_mul_inv, one_mul]
  have hT : Lᵀ * Qᵀ = Qᵀ * Lᵀ := by rw [← transpose_mul, ← transpose_mul, hcomm]
  have h0 := sylvester C.edge Lᵀ Qᵀ
    (fun i l hil => by simp only [L, transpose_apply]; rw [Lo_apply, if_neg (not_le.2 hil)])
    (fun i l hi hl => by simp only [L, transpose_apply]; rw [Lo_diag, Lo_diag]; exact hd i l (fun h' => by subst h'; omega))
    (fun i l hil => by rw [transpose_apply]; exact hQ l i (by omega)) hT
  rw [← transpose_transpose Q, h0, transpose_zero]

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
