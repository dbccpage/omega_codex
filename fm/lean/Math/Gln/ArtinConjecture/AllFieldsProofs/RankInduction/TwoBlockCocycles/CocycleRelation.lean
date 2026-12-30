import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.DensityApplication
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

variable (C) in
def a' (h : Γ) : Mat n k := (sg C : k) • (upperOffBlockPart C.edge (X h).y * Up (X h⁻¹))
variable (C) in
def b' (g : Γ) : Mat n k := (sg C : k) • (Lo (X g) * lowerOffBlockPart C.edge (X g⁻¹).y)

theorem isUpperOffBlock_upperCocycle (h : Γ) : IsUpperOffBlock C.edge (a' C X h) := fun i l hil => by
  rw [a', Matrix.smul_apply, isUpperOffBlock_mul_upper _ (isUpperOffBlock_upperOffBlockPart _) i l hil, smul_zero]
theorem isLowerOffBlock_lowerCocycle (g : Γ) : IsLowerOffBlock C.edge (b' C X g) := fun i l hil => by
  rw [b', Matrix.smul_apply, isLowerOffBlock_lower_mul _ (isLowerOffBlock_lowerOffBlockPart _) i l hil, smul_zero]

theorem a'_inv_mul (g h : Γ) : Up (X g) * a' C X (g⁻¹ * h) * Up (X g⁻¹) - (sg C : k) • (Up (X g) * upperOffBlockPart C.edge (X g⁻¹).y)
    = a' C X h := by
  simp only [a', _root_.mul_inv_rev, inv_inv, map_mul, Up_mul, upperOffBlockPart_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.mul_add, mul_assoc, smul_add]
  simp only [mul_one, Up_mul_inv X]
  simp only [← mul_assoc, Up_mul_inv X, one_mul]
  abel
theorem a'_diff (g h : Γ) : a' C X (g⁻¹ * h) - a' C X g⁻¹ = Up (X g⁻¹) * a' C X h * Up (X g) := by
  simp only [a', _root_.mul_inv_rev, inv_inv, map_mul, Up_mul, upperOffBlockPart_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.mul_add, mul_assoc, smul_add]
  rw [← mul_assoc (Up (X h)) (Up (X h⁻¹)), Up_mul_inv, one_mul]
  abel

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
  (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
  (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y g a = 0)
  (hyγ : ∀ a ∈ hMod' C k, y γ a = 0)
include hγ hind hy hinv hyγ

theorem step5 (g h : Γ) : y g (ofX (a' C X h)) = y h (ofX (b' C X g)) := by
  have hz : ∀ h', y h' (edgeElement C k) = 0 := cocycle_edgeCentral_eq_zero X y hy hinv γ hγ hind hyγ
  have s4 : ∀ h', y h' (uT C k) + y h' (ofX (a' C X h')) = 0 := step4 X γ hγ hind y hy hinv hyγ
  have hv : uT C k + ofX (a' C X (g⁻¹ * h)) ∈ hMod' C k := add_mem uT_mem_hMod (ofX_mem_of_isUpperOffBlock (isUpperOffBlock_upperCocycle X _))
  have h0 : y (g⁻¹ * h) (uT C k + ofX (a' C X (g⁻¹ * h))) = 0 := by rw [map_add]; exact s4 _
  rw [hy _ _ _ hv] at h0
  have hact : act X g⁻¹ (uT C k + ofX (a' C X (g⁻¹ * h))) = uT C k + ofX (a' C X h) + ofX (b' C X g)
      + (((X g⁻¹⁻¹).y (E1 C) (E0 C) * a' C X (g⁻¹ * h) (E0 C) (E1 C) * (X g⁻¹).y (E1 C) (E1 C))
        - (sg C : k) * ((X g⁻¹⁻¹).y (E1 C) (E0 C) * (X g⁻¹).y (E0 C) (E1 C))) • edgeElement C k := by
    rw [map_add, action_eq_offBlock_expansion, act_ofX_of_isUpperOffBlock X _ (isUpperOffBlock_upperCocycle X _), ← a'_inv_mul X g h]
    simp only [inv_inv, b', ofX_sub, ofX_add, ofX_smul]
    module
  rw [hact] at h0
  simp only [map_add, map_smul, hz, smul_zero, add_zero] at h0
  have h1 : y g⁻¹ (uT C k + ofX (a' C X (g⁻¹ * h))) = - y g (ofX (a' C X h)) := by
    have e1 : y g⁻¹ (uT C k) = - y g⁻¹ (ofX (a' C X g⁻¹)) := eq_neg_of_add_eq_zero_left (s4 g⁻¹)
    have e2 : y g⁻¹ (act X g (ofX (a' C X h))) = - y g (ofX (a' C X h)) :=
      y_inv X y hy g (ofX_mem_of_isUpperOffBlock (isUpperOffBlock_upperCocycle X h))
    rw [act_ofX_of_isUpperOffBlock X g (isUpperOffBlock_upperCocycle X h), map_add, map_smul, hz, smul_zero, add_zero, ← a'_diff X g h, ofX_sub, map_sub] at e2
    rw [map_add, e1, ← e2]; abel
  have h1' : y g⁻¹ (uT C k) + y g⁻¹ (ofX (a' C X (g⁻¹ * h))) = - y g (ofX (a' C X h)) := by rw [← map_add]; exact h1
  have s4h := s4 h
  linear_combination (norm := module) h1' + s4h - h0

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
