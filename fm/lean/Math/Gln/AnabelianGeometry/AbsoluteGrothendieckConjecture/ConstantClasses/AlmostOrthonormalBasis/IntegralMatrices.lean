import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthonormalBasis.NormExtension
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
open Matrix
noncomputable section

variable {Φ : Type} [NormedField Φ] [IsUltrametricDist Φ]

theorem norm_sum_le_of_forall_norm_le {ι : Type} (s : Finset ι) (f : ι → Φ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_det_le_one_of_entries_le_one₂ {m : ℕ} (M : Matrix (Fin m) (Fin m) Φ) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine norm_sum_le_of_forall_norm_le _ _ zero_le_one fun σ _ => ?_
  rw [norm_mul, norm_prod]
  have h1 : ‖((Equiv.Perm.sign σ : ℤ) : Φ)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have h2 : ∏ i, ‖M (σ i) i‖ ≤ 1 := Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => h _ _)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_adjugate_le_one_of_entries_le_one {m : ℕ} (M : Matrix (Fin m) (Fin m) Φ) (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : Fin m) :
    ‖M.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  apply norm_det_le_one_of_entries_le_one₂
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact h a b

theorem norm_inv_le_one_of_norm_det_eq_one {m : ℕ} (M : Matrix (Fin m) (Fin m) Φ) (h : ∀ i j, ‖M i j‖ ≤ 1) (hd : ‖M.det‖ = 1)
    (i j : Fin m) : ‖M⁻¹ i j‖ ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hd, inv_one,
    one_mul]
  exact norm_adjugate_le_one_of_entries_le_one M h i j

theorem norm_mulVec_apply_le_of_entries_le_one {m : ℕ} (M : Matrix (Fin m) (Fin m) Φ) (h : ∀ i j, ‖M i j‖ ≤ 1) (x : Fin m → Φ)
    {b : ℝ} (hb : 0 ≤ b) (hx : ∀ j, ‖x j‖ ≤ b) (i : Fin m) : ‖(M *ᵥ x) i‖ ≤ b := by
  rw [Matrix.mulVec, dotProduct]
  refine norm_sum_le_of_forall_norm_le _ _ hb fun j _ => ?_
  rw [norm_mul]
  calc ‖M i j‖ * ‖x j‖ ≤ 1 * b := mul_le_mul (h i j) (hx j) (norm_nonneg _) zero_le_one
    _ = b := one_mul b

theorem mulVec_eq_sum_smul_column {m : ℕ} (g : Matrix (Fin m) (Fin m) Φ) (y : Fin m → Φ) :
    g *ᵥ y = ∑ k, y k • (fun r => g r k) := by
  funext r
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end
end AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
