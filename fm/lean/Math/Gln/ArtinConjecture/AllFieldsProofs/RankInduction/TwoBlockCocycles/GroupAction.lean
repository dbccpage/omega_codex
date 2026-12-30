import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.UnitConjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ : Type} [Field k] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)

theorem X_inv_mul (g : Γ) : X g⁻¹ * X g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem X_mul_inv (g : Γ) : X g * X g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem inverse_X (hX : ∀ g, IsUnit (X g)) (g : Γ) : Ring.inverse (X g) = X g⁻¹ := by
  calc Ring.inverse (X g) = Ring.inverse (X g) * (X g * X g⁻¹) := by rw [X_mul_inv, mul_one]
    _ = X g⁻¹ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ (hX g), one_mul]
theorem Up_inv_mul (g : Γ) : Up (X g⁻¹) * Up (X g) = 1 := by rw [← Up_mul, X_inv_mul, Up_one]
theorem Up_mul_inv (g : Γ) : Up (X g) * Up (X g⁻¹) = 1 := by rw [← Up_mul, X_mul_inv, Up_one]
theorem Lo_inv_mul (g : Γ) : Lo (X g⁻¹) * Lo (X g) = 1 := by rw [← Lo_mul, X_inv_mul, Lo_one]
theorem Lo_mul_inv (g : Γ) : Lo (X g) * Lo (X g⁻¹) = 1 := by rw [← Lo_mul, X_mul_inv, Lo_one]
theorem diag_inv_mul (g : Γ) (i : Fin (n + 1)) : (X g⁻¹).y i i * (X g).y i i = 1 := by
  have := congrFun (congrFun (congrArg MatrixVectorAlgebra.y (X_inv_mul X g)) i) i
  rwa [MatrixVectorAlgebra.mul_y, triangularAlgebraMul_zero_apply_diag, MatrixVectorAlgebra.one_y, Matrix.one_apply_eq] at this
theorem diag_ne_zero (g : Γ) (i : Fin (n + 1)) : (X g).y i i ≠ 0 := fun h => by
  have := diag_inv_mul X g i; rw [h, mul_zero] at this; exact zero_ne_one this

def act (g : Γ) : (MatrixVectorAlgebra n k × k) →ₗ[k] (MatrixVectorAlgebra n k × k) where
  toFun a := (X g⁻¹ * a.1 * X g, a.2)
  map_add' a b := by simp [mul_add, add_mul]
  map_smul' r a := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, RingHom.id_apply]
    rw [mul_smul_comm, smul_mul_assoc]

theorem act_apply (g : Γ) (a : MatrixVectorAlgebra n k × k) : act X g a = (X g⁻¹ * a.1 * X g, a.2) := rfl
theorem act_eq (hX : ∀ g, IsUnit (X g)) (g : Γ) (a : MatrixVectorAlgebra n k × k) :
    (Ring.inverse (X g) * a.1 * X g, a.2) = act X g a := by rw [inverse_X X hX]; rfl
theorem act_mul (g h : Γ) (a : MatrixVectorAlgebra n k × k) : act X (g * h) a = act X h (act X g a) := by
  simp only [act_apply, _root_.mul_inv_rev, map_mul, mul_assoc]
theorem act_one (a : MatrixVectorAlgebra n k × k) : act X 1 a = a := by simp [act_apply]

theorem act_ofX_of_isUpperOffBlock (g : Γ) {Y : Mat n k} (hY : IsUpperOffBlock C.edge Y) : act X g (ofX Y) =
    ofX (Up (X g⁻¹) * Y * Up (X g)) + ((X g⁻¹).y (E1 C) (E0 C) * Y (E0 C) (E1 C) * (X g).y (E1 C) (E1 C)) • edgeElement C k :=
  adP _ _ hY
theorem act_ofM (g : Γ) {Y : Mat n k} (hY : IsLowerOffBlock C.edge Y) : act X g (ofX Y) =
    ofX (Lo (X g⁻¹) * Y * Lo (X g)) + ((X g⁻¹).y (E1 C) (E1 C) * Y (E1 C) (E0 C) * (X g).y (E0 C) (E1 C)) • edgeElement C k :=
  adM _ _ hY
theorem act_edgeCentral (g : Γ) : act X g (edgeElement C k) = edgeElement C k := adZ _ _ (diag_inv_mul X g _)
theorem action_eq_offBlock_expansion (g : Γ) : act X g (uT C k) = uT C k + (sg C : k) • (ofX (Lo (X g⁻¹) * lowerOffBlockPart C.edge (X g).y)
      - ofX (Up (X g⁻¹) * upperOffBlockPart C.edge (X g).y) - ((X g⁻¹).y (E1 C) (E0 C) * (X g).y (E0 C) (E1 C)) • edgeElement C k) :=
  adU _ _ (X_inv_mul X g)

theorem isUpperOffBlock_conj (g : Γ) {Y : Mat n k} (hY : IsUpperOffBlock C.edge Y) : IsUpperOffBlock C.edge (Up (X g⁻¹) * Y * Up (X g)) :=
  isUpperOffBlock_mul_upper _ (isUpperOffBlock_upper_mul _ hY)
theorem isLowerOffBlock_conj (g : Γ) {Y : Mat n k} (hY : IsLowerOffBlock C.edge Y) : IsLowerOffBlock C.edge (Lo (X g⁻¹) * Y * Lo (X g)) :=
  isLowerOffBlock_mul_lower _ (isLowerOffBlock_lower_mul _ hY)

theorem act_mem (g : Γ) {a : MatrixVectorAlgebra n k × k} (ha : a ∈ hMod' C k) : act X g a ∈ hMod' C k := by
  rw [decomp ha, map_add, map_add, map_add, map_smul, map_smul, action_eq_offBlock_expansion, act_ofX_of_isUpperOffBlock X g (isUpperOffBlock_upperOffBlockPart _),
    act_ofM X g (isLowerOffBlock_lowerOffBlockPart _), act_edgeCentral]
  have hP := ofX_mem_of_isUpperOffBlock (R := k) (C := C) (isUpperOffBlock_conj X g (isUpperOffBlock_upperOffBlockPart a.1.y))
  have hM := ofX_mem_of_isLowerOffBlock (R := k) (C := C) (isLowerOffBlock_conj X g (isLowerOffBlock_lowerOffBlockPart a.1.y))
  have hP2 := ofX_mem_of_isUpperOffBlock (R := k) (C := C) (isUpperOffBlock_upper_mul (X g⁻¹) (isUpperOffBlock_upperOffBlockPart (X g).y))
  have hM2 := ofX_mem_of_isLowerOffBlock (R := k) (C := C) (isLowerOffBlock_lower_mul (X g⁻¹) (isLowerOffBlock_lowerOffBlockPart (X g).y))
  have hz := edgeCentral_mem_hMod (C := C) (R := k)
  have hu := uT_mem_hMod (C := C) (R := k)
  refine add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (add_mem hu (Submodule.smul_mem _ _
    (sub_mem (sub_mem hM2 hP2) (Submodule.smul_mem _ _ hz))))) (add_mem hP (Submodule.smul_mem _ _ hz)))
    (add_mem hM (Submodule.smul_mem _ _ hz))) (Submodule.smul_mem _ _ hz)

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
