import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.Normalization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ : Type} [Field k] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)

section gamma
variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
include hγ

theorem Up_γm (m : ℕ) : Up (X (γ ^ m)) = diagonal fun i => (X γ).y i i ^ m := by
  have := Up_hγ X γ hγ 1 m; rwa [one_mul, map_one, Up_one, one_mul] at this
theorem Lo_γ : Lo (X γ) = diagonal fun i => (X γ).y i i := by
  ext i l; rw [Lo_apply, diagonal_apply]
  by_cases h : i = l
  · subst h; simp
  · rw [hγ i l h]; simp [h]
theorem Lo_γm (m : ℕ) : Lo (X (γ ^ m)) = diagonal fun i => (X γ).y i i ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, map_mul, Lo_mul, ih, Lo_γ X γ hγ, diagonal_mul_diagonal]; simp [pow_succ]
theorem γm_offdiag (m : ℕ) (i l : Fin (n + 1)) (h : i ≠ l) : (X (γ ^ m)).y i l = 0 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · have := congrFun (congrFun (Up_γm X γ hγ m) i) l
    rwa [Up_apply, if_pos h'.le, diagonal_apply_ne _ h] at this
  · have := congrFun (congrFun (Lo_γm X γ hγ m) i) l
    rwa [Lo_apply, if_pos h'.le, diagonal_apply_ne _ h] at this
theorem upperOffBlockPart_pow_eq_zero (m : ℕ) : upperOffBlockPart C.edge (X (γ ^ m)).y = 0 := by
  ext i l; simp only [upperOffBlockPart, of_apply, Matrix.zero_apply]
  split_ifs with h
  · exact γm_offdiag X γ hγ m i l (fun h' => by subst h'; omega)
  · rfl
theorem lowerOffBlockPart_pow_eq_zero (m : ℕ) : lowerOffBlockPart C.edge (X (γ ^ m)).y = 0 := by
  ext i l; simp only [lowerOffBlockPart, of_apply, Matrix.zero_apply]
  split_ifs with h
  · exact γm_offdiag X γ hγ m i l (fun h' => by subst h'; omega)
  · rfl

include hind in
theorem Up_γm_inv (m : ℕ) : Up (X (γ ^ m)⁻¹) = diagonal fun i => ((X γ).y i i ^ m)⁻¹ := by
  have h1 : Up (X (γ ^ m)) * diagonal (fun i => ((X γ).y i i ^ m)⁻¹) = 1 := by
    rw [Up_γm X γ hγ, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (pow_ne_zero _ (d_ne_zero X γ hind i))
  calc Up (X (γ ^ m)⁻¹) = Up (X (γ ^ m)⁻¹) * (Up (X (γ ^ m)) * diagonal (fun i => ((X γ).y i i ^ m)⁻¹)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, Up_inv_mul, one_mul]
include hind in
theorem Lo_γm_inv (m : ℕ) : Lo (X (γ ^ m)⁻¹) = diagonal fun i => ((X γ).y i i ^ m)⁻¹ := by
  have h1 : Lo (X (γ ^ m)) * diagonal (fun i => ((X γ).y i i ^ m)⁻¹) = 1 := by
    rw [Lo_γm X γ hγ, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (pow_ne_zero _ (d_ne_zero X γ hind i))
  calc Lo (X (γ ^ m)⁻¹) = Lo (X (γ ^ m)⁻¹) * (Lo (X (γ ^ m)) * diagonal (fun i => ((X γ).y i i ^ m)⁻¹)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, Lo_inv_mul, one_mul]

end gamma

variable (e : ℕ)
def crossMatrixLinear : (OffBlockIndexPair n e → k) →ₗ[k] Mat n k where
  toFun := upperOffBlockMat e
  map_add' v w := by ext i l; simp only [upperOffBlockMat, of_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c v := by ext i l; simp only [upperOffBlockMat, of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp
def lowerOffBlockMatLinear : (OffBlockIndexPair n e → k) →ₗ[k] Mat n k where
  toFun := matM e
  map_add' v w := by ext i l; simp only [matM, of_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c v := by ext i l; simp only [matM, of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp
def crossVectorLinear : Mat n k →ₗ[k] (OffBlockIndexPair n e → k) where
  toFun := upperOffBlockVec e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def lowerOffBlockVecLinear : Mat n k →ₗ[k] (OffBlockIndexPair n e → k) where
  toFun := lowerOffBlockVec e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ℓP (V W : Mat n k) : (OffBlockIndexPair n e → k) →ₗ[k] (OffBlockIndexPair n e → k) :=
  crossVectorLinear e ∘ₗ LinearMap.mulLeft k V ∘ₗ LinearMap.mulRight k W ∘ₗ crossMatrixLinear e
def ℓM (V W : Mat n k) : (OffBlockIndexPair n e → k) →ₗ[k] (OffBlockIndexPair n e → k) :=
  lowerOffBlockVecLinear e ∘ₗ LinearMap.mulLeft k V ∘ₗ LinearMap.mulRight k W ∘ₗ lowerOffBlockMatLinear e
theorem ℓP_apply (V W : Mat n k) (v : OffBlockIndexPair n e → k) : ℓP e V W v = upperOffBlockVec e (V * upperOffBlockMat e v * W) := by
  simp [ℓP, crossMatrixLinear, crossVectorLinear, mul_assoc]; rfl
theorem ℓM_apply (V W : Mat n k) (v : OffBlockIndexPair n e → k) : ℓM e V W v = lowerOffBlockVec e (V * matM e v * W) := by
  simp [ℓM, lowerOffBlockMatLinear, lowerOffBlockVecLinear, mul_assoc]; rfl

def ofMatrixLinear : Mat n k →ₗ[k] (MatrixVectorAlgebra n k × k) where
  toFun := ofX
  map_add' := ofX_add
  map_smul' := ofX_smul

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
