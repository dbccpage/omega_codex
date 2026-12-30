import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IrreducibleTensor

variable {x : LocalCorrespondence.LF}

theorem deg_mul (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_zpow (a : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (a ^ k) = k * LocalCorrespondence.LF.deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem detOn_bot {n : ℕ} (A : LocalCorrespondence.Mat n) : LocalCorrespondence.detOn A ⊥ = 1 := by
  unfold LocalCorrespondence.detOn
  rw [dif_pos (fun a ha => by rw [(Submodule.mem_bot ℂ).1 ha, map_zero]; exact zero_mem _)]
  exact LinearMap.det_eq_one_of_subsingleton _

theorem mem_inv_iff {n : ℕ} (U : LocalCorrespondence.WD x n) (u : Fin n → ℂ) :
    u ∈ U.inv ↔ ∀ w : x.W, LocalCorrespondence.LF.deg w = 0 → U.ρ w *ᵥ u = u := by
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero]

def columnLinearMap₂ {n m : ℕ} (j : Fin m) : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin n → ℂ) where
  toFun P := fun i => P i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def AA {n m l : ℕ} (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) :
    Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin l → ℂ) :=
  ∑ j : Fin m, (t.flip (Pi.single j 1)).comp (columnLinearMap₂ j)

theorem bilinear_column_sum_apply {n m l : ℕ} (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) (P : Matrix (Fin n) (Fin m) ℂ) :
    AA t P = ∑ j, t (fun i => P i j) (Pi.single j 1) := by
  simp [AA, columnLinearMap₂]; rfl

theorem AA_vecMulVec {n m l : ℕ} (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) (a : Fin n → ℂ) (b : Fin m → ℂ) :
    AA t (vecMulVec a b) = t a b := by
  rw [bilinear_column_sum_apply]
  have e : ∀ j, (fun i => vecMulVec a b i j) = b j • a := fun j => by
    ext i; simp [vecMulVec_apply, mul_comm]
  simp_rw [e, LinearMap.map_smul₂, ← map_smul, ← map_sum]
  congr 1
  ext k; simp [Finset.sum_apply, Pi.single_apply]

theorem mulVec_AA_eq_AA_mul_mul_transpose {n m l : ℕ} (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (M' : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin l) (Fin l) ℂ)
    (h : ∀ a b, Q *ᵥ t a b = t (M *ᵥ a) (M' *ᵥ b)) (P : Matrix (Fin n) (Fin m) ℂ) :
    Q *ᵥ AA t P = AA t (M * P * M'ᵀ) := by
  have e : M * P * M'ᵀ = ∑ j, vecMulVec (M *ᵥ fun i => P i j) (M' *ᵥ Pi.single j 1) := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_mul]
    simp only [Matrix.sum_apply, vecMulVec_apply, mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul]
  rw [e, map_sum, bilinear_column_sum_apply, Matrix.mulVec_sum]
  simp_rw [h, AA_vecMulVec]

theorem inv_bot {n m : ℕ} (V : LocalCorrespondence.WD x n) (V' : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x (n * m)) (hmn : m < n) (hV : V.Irr)
    (hT : V.IsTensorProductWD V' U) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) : U.inv = ⊥ := by
  obtain ⟨-, t, hspan, ht⟩ := hT
  have hsurj : Function.Surjective (AA t) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    exact ⟨vecMulVec a b, AA_vecMulVec t a b⟩
  have hinj : Function.Injective (AA t) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_matrix])).2 hsurj
  have heq : ∀ w P, U.ρ w *ᵥ AA t P = AA t (V.ρ w * P * (V'.ρ w)ᵀ) := fun w P =>
    mulVec_AA_eq_AA_mul_mul_transpose t _ _ _ (fun a b => (ht a b).2 w) P
  by_contra hne
  have hstab : ∀ u ∈ U.inv, (U.ρ Φ).mulVecLin u ∈ U.inv := fun u hu => by
    rw [mem_inv_iff] at hu ⊢
    intro w hw
    have h0 : LocalCorrespondence.LF.deg (Φ⁻¹ * w * Φ) = 0 := by
      rw [deg_mul, deg_mul, show Φ⁻¹ = Φ ^ (-1 : ℤ) by simp, deg_zpow, hw]; ring
    have e : w * Φ = Φ * (Φ⁻¹ * w * Φ) := by group
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, e, map_mul, ← Matrix.mulVec_mulVec, hu _ h0]
  have : Nontrivial U.inv := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((U.ρ Φ).mulVecLin.restrict hstab)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have uΦ : U.ρ Φ *ᵥ (v : Fin (n * m) → ℂ) = c • (v : Fin (n * m) → ℂ) := congrArg Subtype.val hv.apply_eq_smul
  have u0 : (v : Fin (n * m) → ℂ) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have uinv := (mem_inv_iff U _).1 v.2
  set u : Fin (n * m) → ℂ := (v : Fin (n * m) → ℂ) with hu
  have hinvΦ : U.ρ Φ⁻¹ *ᵥ (U.ρ Φ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  have c0 : c ≠ 0 := fun h => u0 (by rw [← hinvΦ, uΦ, h, zero_smul, Matrix.mulVec_zero])
  have uΦi : U.ρ Φ⁻¹ *ᵥ u = c⁻¹ • u := by
    rw [uΦ, Matrix.mulVec_smul] at hinvΦ
    calc U.ρ Φ⁻¹ *ᵥ u = c⁻¹ • (c • U.ρ Φ⁻¹ *ᵥ u) := by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
      _ = c⁻¹ • u := by rw [hinvΦ]
  have hpow : ∀ k : ℤ, ∃ d : ℂ, U.ρ (Φ ^ k) *ᵥ u = d • u := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d * c, by rw [_root_.zpow_add_one, map_mul, ← Matrix.mulVec_mulVec, uΦ, Matrix.mulVec_smul, hd, smul_smul,
        mul_comm c d]⟩
    | pred k ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d * c⁻¹, by rw [_root_.zpow_sub_one, map_mul, ← Matrix.mulVec_mulVec, uΦi, Matrix.mulVec_smul, hd, smul_smul,
        mul_comm c⁻¹ d]⟩
  have hsc : ∀ w : x.W, ∃ d : ℂ, U.ρ w *ᵥ u = d • u := fun w => by
    obtain ⟨d, hd⟩ := hpow (-LocalCorrespondence.LF.deg w)
    have h0 : LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := by rw [deg_mul, deg_zpow, hΦ]; ring
    have e : w = (w * Φ ^ LocalCorrespondence.LF.deg w) * Φ ^ (-LocalCorrespondence.LF.deg w) := by rw [_root_.zpow_neg, mul_inv_cancel_right]
    refine ⟨d, ?_⟩
    rw [e, map_mul, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul, uinv _ h0]
  obtain ⟨P, hP⟩ := hsurj u
  have P0 : P ≠ 0 := fun h => u0 (by rw [← hP, h, map_zero])
  have hPw : ∀ w, ∃ d : ℂ, V.ρ w * P * (V'.ρ w)ᵀ = d • P := fun w => by
    obtain ⟨d, hd⟩ := hsc w
    refine ⟨d, hinj ?_⟩
    rw [← heq, hP, hd, map_smul, hP]
  let S : Submodule ℂ (Fin n → ℂ) := LinearMap.range P.mulVecLin
  have hS : ∀ w, ∀ a ∈ S, V.ρ w *ᵥ a ∈ S := by
    rintro w _ ⟨b, rfl⟩
    obtain ⟨d, hd⟩ := hPw w
    have e1 : (V'.ρ w)ᵀ * (V'.ρ w⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]
    have e2 : V.ρ w * P = d • (P * (V'.ρ w⁻¹)ᵀ) := by
      calc V.ρ w * P = V.ρ w * P * ((V'.ρ w)ᵀ * (V'.ρ w⁻¹)ᵀ) := by rw [e1, Matrix.mul_one]
        _ = (V.ρ w * P * (V'.ρ w)ᵀ) * (V'.ρ w⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
        _ = d • (P * (V'.ρ w⁻¹)ᵀ) := by rw [hd, Matrix.smul_mul]
    refine ⟨d • ((V'.ρ w⁻¹)ᵀ *ᵥ b), ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, e2, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  rcases hV.2 S hS with h | h
  · apply P0
    have : Matrix.toLin' P = 0 := LinearMap.range_eq_bot.1 h
    exact (Matrix.toLin' (R := ℂ) (m := Fin n) (n := Fin m)).map_eq_zero_iff.1 this
  · have h1 := LinearMap.finrank_range_le P.mulVecLin
    change Module.finrank ℂ S ≤ _ at h1
    rw [h, finrank_top] at h1
    simp at h1
    omega

theorem inv_lFactor_tensor_eq_one {n m : ℕ} (V : LocalCorrespondence.WD x n) (V' : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x (n * m)) (hmn : m < n) (hV : V.Irr)
    (hT : V.IsTensorProductWD V' U) (Φ : x.W) (s : ℂ) (hΦ : LocalCorrespondence.LF.deg Φ = -1) : U.WeilDeligneLFactorInv Φ s = 1 := by
  unfold LocalCorrespondence.WD.WeilDeligneLFactorInv LocalCorrespondence.WD.inertiaInvariantsKerMonodromy
  rw [inv_bot V V' U hmn hV hT Φ hΦ, bot_inf_eq]
  exact detOn_bot _

end ArtinGaloisProofs.IrreducibleTensor
