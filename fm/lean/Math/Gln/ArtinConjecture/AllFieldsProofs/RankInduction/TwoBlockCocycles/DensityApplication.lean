import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.UniqueSolutions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

theorem dual_ofX_eq_dotProduct_upperOffBlockVec (f : Module.Dual k E) (Y : MatrixVectorAlgebra n k × k →ₗ[k] E) {P : Mat n k} (hP : IsUpperOffBlock C.edge P) :
    f (Y (ofX P)) = (fun s : OffBlockIndexPair n C.edge => f (Y (ofX (Matrix.single s.1.1 s.1.2 1)))) ⬝ᵥ upperOffBlockVec C.edge P := by
  have h1 : ofX P = ∑ s : OffBlockIndexPair n C.edge, upperOffBlockVec C.edge P s • ofX (Matrix.single s.1.1 s.1.2 (1 : k)) := by
    conv_lhs => rw [eq_sum_single_P hP]
    change ofMatrixLinear _ = _
    rw [map_sum]; simp only [map_smul]; rfl
  rw [h1, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _
theorem dual_ofX_eq_dotProduct_lowerOffBlockVec (f : Module.Dual k E) (Y : MatrixVectorAlgebra n k × k →ₗ[k] E) {Q : Mat n k} (hQ : IsLowerOffBlock C.edge Q) :
    f (Y (ofX Q)) = (fun s : OffBlockIndexPair n C.edge => f (Y (ofX (Matrix.single s.1.2 s.1.1 1)))) ⬝ᵥ lowerOffBlockVec C.edge Q := by
  have h1 : ofX Q = ∑ s : OffBlockIndexPair n C.edge, lowerOffBlockVec C.edge Q s • ofX (Matrix.single s.1.2 s.1.1 (1 : k)) := by
    conv_lhs => rw [eq_sum_single_M hQ]
    change ofMatrixLinear _ = _
    rw [map_sum]; simp only [map_smul]; rfl
  rw [h1, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
  (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
  (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y g a = 0)
  (hyγ : ∀ a ∈ hMod' C k, y γ a = 0)
include hγ hind hy hinv hyγ

theorem step4 (h : Γ) :
    y h (uT C k) + y h (ofX ((sg C : k) • (upperOffBlockPart C.edge (X h).y * Up (X h⁻¹)))) = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_
  let χ : OffBlockIndexPair n C.edge → k := fun r => (X γ).y r.1.1 r.1.1 / (X γ).y r.1.2 r.1.2
  let A := LinearMap.toMatrix' (ℓP C.edge (Up (X h⁻¹)) (Up (X h)))
  let A' := LinearMap.toMatrix' (ℓP C.edge (Up (X h)) (Up (X h⁻¹)))
  let B := LinearMap.toMatrix' (ℓM C.edge (Lo (X h⁻¹)) (Lo (X h)))
  have hVW : Up (X h⁻¹) * Up (X h) = 1 := Up_inv_mul X h
  have hWV : Up (X h) * Up (X h⁻¹) = 1 := Up_mul_inv X h
  have hAA' : A * A' = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, ℓP_apply, ℓP_apply, upperOffBlockMat_upperOffBlockVec (isUpperOffBlock_mul_upper _ (isUpperOffBlock_upper_mul _ (isUpperOffBlock_upperOffBlockMat v))), LinearMap.id_apply]
    rw [show Up (X h⁻¹) * (Up (X h) * upperOffBlockMat C.edge v * Up (X h⁻¹)) * Up (X h) = upperOffBlockMat C.edge v by
      simp only [← mul_assoc, hVW, one_mul]; rw [mul_assoc, hVW, mul_one], upperOffBlockVec_upperOffBlockMat]
  have hA : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hAA'
  let r := upperOffBlockVec C.edge ((sg C : k) • (Up (X h⁻¹) * upperOffBlockPart C.edge (X h).y))
  let t := lowerOffBlockVec C.edge ((sg C : k) • (Lo (X h⁻¹) * lowerOffBlockPart C.edge (X h).y))
  obtain ⟨m0, hm0⟩ := eventually_diag_entries_distinct X γ hγ hind h
  have hχ := no_relation (e := C.edge) (fun i => (X γ).y i i) (d_ne_zero X γ hind) hind
  have key := density χ hχ A B hA r t _ _ (f (y h (uT C k))) m0 (fun m hm => by
    have hd := hm0 m hm
    have hinjA : Function.Injective (A - diagonal fun s => χ s ^ m).mulVec := by
      intro v w hvw
      have h0 : (A - diagonal fun s => χ s ^ m) *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
      rw [sub_mulVec, LinearMap.toMatrix'_mulVec, ℓP_apply, sub_eq_zero] at h0
      have hz := eq_zero_of_upper_homogeneous_eq X γ hγ hind h m hd (isUpperOffBlock_upperOffBlockMat (v - w)) (by
        rw [h0, upperOffBlockVec_upperOffBlockMat]; funext s; rw [mulVec_diagonal])
      have : v - w = 0 := by rw [← upperOffBlockVec_upperOffBlockMat (e := C.edge) (v - w), hz]; rfl
      exact sub_eq_zero.1 this
    have hinjB : Function.Injective (1 - diagonal (fun s => χ s ^ m) * B).mulVec := by
      intro v w hvw
      have h0 : (1 - diagonal (fun s => χ s ^ m) * B) *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ℓM_apply, sub_eq_zero] at h0
      have hz := eq_zero_of_lower_homogeneous_eq X γ hγ hind h m hd (isLowerOffBlock_lowerOffBlockMat (v - w)) (by
        rw [lowerOffBlockVec_lowerOffBlockMat]; conv_lhs => rw [h0]
        funext s; rw [mulVec_diagonal])
      have : v - w = 0 := by rw [← lowerOffBlockVec_lowerOffBlockMat (e := C.edge) (v - w), hz]; rfl
      exact sub_eq_zero.1 this
    obtain ⟨pv, hpv⟩ := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinjA) r
    obtain ⟨qv, hqv⟩ := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinjB)
      (diagonal (fun s => χ s ^ m) *ᵥ t)
    refine ⟨pv, qv, hpv, hqv, ?_⟩
    have hPe := hP_of (C := C) X γ hγ hind h m (isUpperOffBlock_upperOffBlockMat pv) (by
      rw [upperOffBlockVec_upperOffBlockMat]
      refine Eq.trans ?_ hpv
      rw [sub_mulVec, LinearMap.toMatrix'_mulVec, ℓP_apply]
      congr 1; funext s; rw [mulVec_diagonal])
    have hMe := lower_block_equation_of_vec_eq (C := C) X γ hγ hind h m (isLowerOffBlock_lowerOffBlockMat qv) (by
      rw [lowerOffBlockVec_lowerOffBlockMat]
      have := hqv
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ℓM_apply] at this
      funext s
      have hs := congrFun this s
      rw [Pi.sub_apply, mulVec_diagonal, mulVec_diagonal] at hs
      rw [Pi.sub_apply, hs])
    have hE : E1 C ≠ E0 C := by simp [Fin.ext_iff]
    have hfix := fixed_vec X (h * γ ^ m) (isUpperOffBlock_upperOffBlockMat pv) (isLowerOffBlock_lowerOffBlockMat qv) (hd _ _ hE) hPe hMe
    have hmem : uT C k + ofX (upperOffBlockMat C.edge pv) + ofX (matM C.edge qv) ∈ hMod' C k :=
      add_mem (add_mem uT_mem_hMod (ofX_mem_of_isUpperOffBlock (isUpperOffBlock_upperOffBlockMat _))) (ofX_mem_of_isLowerOffBlock (isLowerOffBlock_lowerOffBlockMat _))
    have h0 := hinv (h * γ ^ m) (sep_of_distinct X _ hd) _ hmem hfix
    rw [y_pow X y hy γ hyγ h m hmem, map_add, map_add] at h0
    have := congrArg f h0
    rw [map_add, map_add, map_zero, dual_ofX_eq_dotProduct_upperOffBlockVec f (y h) (isUpperOffBlock_upperOffBlockMat pv), dual_ofX_eq_dotProduct_lowerOffBlockVec f (y h) (isLowerOffBlock_lowerOffBlockMat qv),
      upperOffBlockVec_upperOffBlockMat, lowerOffBlockVec_lowerOffBlockMat] at this
    exact this)
  rw [Matrix.inv_eq_right_inv hAA'] at key
  have hisP : IsUpperOffBlock C.edge ((sg C : k) • (upperOffBlockPart C.edge (X h).y * Up (X h⁻¹))) := fun i l hil => by
    rw [Matrix.smul_apply, isUpperOffBlock_mul_upper _ (isUpperOffBlock_upperOffBlockPart _) i l hil, smul_zero]
  have hisP' : IsUpperOffBlock C.edge ((sg C : k) • (Up (X h⁻¹) * upperOffBlockPart C.edge (X h).y)) := fun i l hil => by
    rw [Matrix.smul_apply, isUpperOffBlock_upper_mul _ (isUpperOffBlock_upperOffBlockPart _) i l hil, smul_zero]
  have hA'r : A' *ᵥ r = upperOffBlockVec C.edge ((sg C : k) • (upperOffBlockPart C.edge (X h).y * Up (X h⁻¹))) := by
    rw [LinearMap.toMatrix'_mulVec, ℓP_apply, upperOffBlockMat_upperOffBlockVec hisP']
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, hWV, one_mul]
  rw [hA'r, ← dual_ofX_eq_dotProduct_upperOffBlockVec f (y h) hisP] at key
  rw [map_add]
  exact key

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
