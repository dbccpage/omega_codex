import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.e_ranks
open LocalCorrespondence (WD)
variable {x : LocalCorrespondence.LF}

theorem tr_sum {k n : ℕ} {d : Fin k → ℕ} {U : ∀ i, WD x (d i)} {z : Fin k → ℂ} {V : WD x n}
    (h : WD.IsSum U z V) : n = ∑ i, d i ∧ V.tr = ∑ i, (U i).tr * LocalCorrespondence.LF.nrm (z i) := by
  obtain ⟨hn, j, hj, hw⟩ := h
  refine ⟨hn, ?_⟩
  have e : (Σ i, Fin (d i)) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hn])
  let J : Matrix (Fin n) (Σ i, Fin (d i)) ℂ := Matrix.of fun a p => j p.1 a p.2
  let M : LocalCorrespondence.Mat n := J.submatrix id e.symm
  have hs : LinearMap.range M.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← hj, iSup_le_iff]
    rintro i _ ⟨a, rfl⟩
    refine ⟨fun b => (Pi.single i a : ∀ i, Fin (d i) → ℂ) (e.symm b).1 (e.symm b).2, ?_⟩
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, J, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    rw [Equiv.sum_comp e.symm (fun p => j p.1 r p.2 * (Pi.single i a : ∀ i, Fin (d i) → ℂ) p.1 p.2),
      Fintype.sum_sigma, Fintype.sum_eq_single i]
    · simp
    · intro q hq
      simp [Pi.single_eq_of_ne hq]
  have hM : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 hs)
  funext w
  let D : Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ :=
    Matrix.blockDiagonal' fun i => LocalCorrespondence.LF.nrm (z i) w • (U i).ρ w
  have h1 : V.ρ w * J = J * D := by
    ext a ⟨i, b⟩
    have := congrFun (congrFun ((hw i).2 w) a) b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, J, Matrix.of_apply]
    rw [this, Fintype.sum_sigma, Fintype.sum_eq_single i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [D]; ring
    · intro q hq
      simp [D, Matrix.blockDiagonal'_apply_ne _ _ _ hq]
  have h2 : V.ρ w * M = M * D.submatrix e.symm e.symm := by
    rw [show M * D.submatrix e.symm e.symm = (J * D).submatrix id e.symm from Matrix.submatrix_mul_equiv _ _ _ _ _, ← h1]
    rfl
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM
  have h3 : D.submatrix e.symm e.symm = M⁻¹ * V.ρ w * M := by
    rw [mul_assoc, h2, ← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul]
  have h4 : (V.ρ w).trace = D.trace := by
    have : (D.submatrix e.symm e.symm).trace = (V.ρ w).trace := by
      rw [h3, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hd, one_mul]
    rw [← this]
    exact Equiv.sum_comp e.symm (fun p => D p p)
  show (V.ρ w).trace = _
  rw [h4, Matrix.trace_blockDiagonal', Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [WD.tr, mul_comm]

theorem trace_of_isTensor {n m l : ℕ} {U : WD x n} {V : WD x m} {T : WD x l} (h : U.IsTensorProductWD V T) : T.tr = U.tr * V.tr := by
  obtain ⟨hl, t, ht, hw⟩ := h
  have hs : Function.Surjective (TensorProduct.lift t) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ht, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a ⊗ₜ b, TensorProduct.lift.tmul a b⟩
  have hi : Function.Injective (TensorProduct.lift t) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hl])).2 hs
  let E : (Fin n → ℂ) ⊗[ℂ] (Fin m → ℂ) ≃ₗ[ℂ] (Fin l → ℂ) := LinearEquiv.ofBijective _ ⟨hi, hs⟩
  funext w
  have h1 : E.conj (TensorProduct.map (U.ρ w).mulVecLin (V.ρ w).mulVecLin) = (T.ρ w).mulVecLin := by
    apply LinearMap.ext
    intro y
    obtain ⟨y, rfl⟩ := E.surjective y
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [E, TensorProduct.map_tmul, LinearEquiv.ofBijective_apply, TensorProduct.lift.tmul, Matrix.mulVecLin_apply]
      exact ((hw a b).2 w).symm
    | add a b ha hb => simp only [map_add, ha, hb]
  have h2 := congrArg (LinearMap.trace ℂ (Fin l → ℂ)) h1
  rw [LinearMap.trace_conj', LinearMap.trace_tensorProduct'] at h2
  simp only [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at h2
  exact h2.symm

theorem tr_dual {n : ℕ} {U V : WD x n} (h : U.IsDual V) (w : x.W) : V.tr w = U.tr w⁻¹ := by
  obtain ⟨B, -, hB⟩ := h
  have h0 : (U.ρ w⁻¹)ᵀ * (U.ρ w)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
  have h1 : B.val * V.ρ w = (U.ρ w⁻¹)ᵀ * B.val := by
    conv_rhs => rw [← hB w]
    rw [← mul_assoc, ← mul_assoc, h0, one_mul]
  have h2 : V.ρ w = (↑B⁻¹ : LocalCorrespondence.Mat n) * (U.ρ w⁻¹)ᵀ * B.val := by
    rw [mul_assoc, ← h1, ← mul_assoc]; simp
  simp only [WD.tr]
  rw [h2, Matrix.trace_mul_cycle]
  simp

end ArtinGaloisProofs.e_ranks
