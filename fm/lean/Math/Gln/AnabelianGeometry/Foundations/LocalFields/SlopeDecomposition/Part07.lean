import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.UnitDeterminant
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.ContractedVectorsDescent
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K} {π : K}

theorem exists_adapted_basis_submodule {F : Type} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    ∃ (a b : ℕ) (Q1 : Matrix (Fin n) (Fin a) F) (Q2 : Matrix (Fin n) (Fin b) F) (R1 : Matrix (Fin a) (Fin n) F)
      (R2 : Matrix (Fin b) (Fin n) F), fromCols Q1 Q2 * fromRows R1 R2 = 1 ∧ fromRows R1 R2 * fromCols Q1 Q2 = 1 ∧
      ∀ v, v ∈ W ↔ R2 *ᵥ v = 0 := by
  obtain ⟨W', h⟩ := W.exists_isCompl
  let e := (Submodule.prodEquivOfIsCompl W W' h).symm ≪≫ₗ
    ((Module.finBasis F W).equivFun.prodCongr (Module.finBasis F W').equivFun) ≪≫ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ F F).symm
  have he : (LinearMap.toMatrix' e.toLinearMap).mulVec = e := funext fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  obtain ⟨Q, q1, q2⟩ := exists_inverse_of_bijective_mulVec (LinearMap.toMatrix' e.toLinearMap) (he ▸ e.bijective)
  refine ⟨_, _, Q.toCols₁, Q.toCols₂, (LinearMap.toMatrix' e.toLinearMap).toRows₁,
    (LinearMap.toMatrix' e.toLinearMap).toRows₂, by simpa using q2, by simpa using q1, fun v => ?_⟩
  have : (LinearMap.toMatrix' e.toLinearMap).toRows₂ *ᵥ v =
      (Module.finBasis F W').equivFun ((Submodule.prodEquivOfIsCompl W W' h).symm v).2 :=
    funext fun r => congrFun (congrFun he v) (Sum.inr r)
  rw [this, LinearEquiv.map_eq_zero_iff, Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]

theorem exists_semilinear_block_diagonal [IsUltrametricDist K] [CompleteSpace K] (hs : ∀ x, ‖si x‖ = ‖x‖) {n a b : ℕ}
    {Q1 : Matrix (Fin n) (Fin a) K} {Q2 : Matrix (Fin n) (Fin b) K} {R1 : Matrix (Fin a) (Fin n) K}
    {R2 : Matrix (Fin b) (Fin n) K} (q1 : fromCols Q1 Q2 * fromRows R1 R2 = 1)
    (q2 : fromRows R1 R2 * fromCols Q1 Q2 = 1) {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M)
    (key : ∀ v, Tendsto (fun n => (semilinearMulVec si M)^[n] v) atTop (nhds 0) ↔ R2 *ᵥ v = 0) :
    IsUnit (R1 * M * Q1.map si) ∧ IsUnit (R2 * M * Q2.map si) ∧ ∃ (Q : Matrix (Fin n) (Fin a ⊕ Fin b) K)
      (Q' : Matrix (Fin a ⊕ Fin b) (Fin n) K), Q * Q' = 1 ∧ Q' * Q = 1 ∧
      M * Q.map si = Q * fromBlocks (R1 * M * Q1.map si) 0 0 (R2 * M * Q2.map si) := by
  have q3 := q2
  have q4 := q1
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at q3
  rw [fromCols_mul_fromRows] at q4
  obtain ⟨e11, e12, e21, e22⟩ := q3
  have k1 := fun v => (key (Q1 *ᵥ v)).2 (by rw [mulVec_mulVec, e21, zero_mulVec])
  have z : R2 * M * Q1.map si = 0 := by
    refine Matrix.ext_iff_mulVec.2 fun v => ?_
    obtain ⟨v, rfl⟩ := (Function.Surjective.comp_left si.surjective) v
    have := (key _).1 ((tendsto_add_atTop_iff_nat 1).2 (k1 v))
    rw [semilinearMulVec_eq, map_mulVec_eq_map_mulVec_map₂, mulVec_mulVec, mulVec_mulVec] at this
    rw [zero_mulVec]; exact this
  set A := R1 * M * Q1.map si with hA
  set B := R1 * M * Q2.map si with hB
  set C := R2 * M * Q2.map si with hC
  have eN : fromRows R1 R2 * M * (fromCols Q1 Q2).map si = fromBlocks A B 0 C := by
    rw [fromCols_map, fromRows_mul, fromRows_mul_fromCols, z]
  have m1 : (fromCols Q1 Q2).map si * (fromRows R1 R2).map si = 1 := by
    rw [← matrix_map_mul_si, q1, Matrix.map_one _ (map_zero si) (map_one si)]
  have mi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hM)
  have un : IsUnit (fromBlocks A B 0 C) :=
    IsUnit.of_mul_eq_one ((fromRows R1 R2).map si * (M⁻¹ * fromCols Q1 Q2)) (by
      rw [← eN, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), m1, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc M, mi, Matrix.one_mul, q2])
  obtain ⟨uA, uC⟩ := isUnit_fromBlocks_zero₂₁.1 un
  have cA : M * Q1.map si = Q1 * A := by
    rw [← Matrix.one_mul (M * _), ← q4, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc R2, z, ← Matrix.mul_assoc R1]; simp [hA]
  have cC : C * R2.map si = R2 * M := by
    rw [fromCols_map, fromRows_map, fromCols_mul_fromRows] at m1
    rw [← Matrix.mul_one (R2 * M), ← m1, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, z]; simp [hC]
  obtain ⟨c, c0, hc⟩ := exists_norm_le_tendsto_semilinearMulVec_iterate_sub hs hM
  obtain ⟨c1, c10, h1⟩ := exists_norm_mulVec_le R2
  obtain ⟨c2, c20, h2⟩ := exists_norm_mulVec_le Q2
  obtain ⟨c3, c30, h3⟩ := exists_norm_mulVec_le R1
  obtain ⟨X, hX⟩ := exists_mul_map_add_eq_mul hs A B uC (c := c1 * (c * c2)) (fun v => by
      refine squeeze_zero_norm (fun n => ?_) (by simpa using (k1 v).norm.const_mul c3)
      refine le_of_eq_of_le ?_ (h3 _)
      rw [semilinearMulVec_iterate_mulVec cA, mulVec_mulVec, e11, one_mulVec]) fun j y => by
    obtain ⟨Y, hY⟩ := ((semilinearMulVec_bijective_of_isUnit (si := si) hM).iterate j).2 (Q2 *ᵥ (semilinearMulVec si C)^[j] y)
    have e : R2 *ᵥ Y = y := ((semilinearMulVec_bijective_of_isUnit (si := si) uC).iterate j).1 (by
      rw [semilinearMulVec_iterate_mulVec cC, hY, mulVec_mulVec, e22, one_mulVec])
    obtain ⟨w, hw, t⟩ := hc j Y
    rw [key, mulVec_sub, sub_eq_zero, e] at t
    rw [hY] at hw
    calc ‖y‖ ≤ c1 * ‖w‖ := t ▸ h1 w
      _ ≤ c1 * (c * (c2 * _)) := by gcongr; exact hw.trans (by gcongr; exact h2 _)
      _ = _ := by ring
  have f1 : ∀ X : Matrix (Fin a) (Fin b) K,
      fromBlocks (1 : Matrix (Fin a) (Fin a) K) X 0 (1 : Matrix (Fin b) (Fin b) K) *
      fromBlocks (1 : Matrix (Fin a) (Fin a) K) (-X) 0 (1 : Matrix (Fin b) (Fin b) K) =
      (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) K) := fun X => by
    simp [fromBlocks_multiply]
  refine ⟨uA, uC, fromCols Q1 Q2 * fromBlocks (1 : Matrix (Fin a) (Fin a) K) X 0 (1 : Matrix (Fin b) (Fin b) K),
    fromBlocks (1 : Matrix (Fin a) (Fin a) K) (-X) 0 (1 : Matrix (Fin b) (Fin b) K) * fromRows R1 R2, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks _ _ _ _), f1, Matrix.one_mul, q1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fromRows _ _), q2, Matrix.one_mul, mul_eq_one_comm, f1]
  · rw [matrix_map_mul_si, ← Matrix.mul_assoc, ← Matrix.one_mul M, ← q1, Matrix.mul_assoc _ _ M,
      Matrix.mul_assoc _ _ (Matrix.map (fromCols _ _) _), eN, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp [fromBlocks_multiply, fromBlocks_map, hX]

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
