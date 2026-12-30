import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.UnramifiedWeilDeligne
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_comp
open LocalCorrespondence (WD)
open ArtinGalois.Pair (ps)
variable {x : LocalCorrespondence.LF} {n k : ℕ} {d : Fin k → ℕ}

theorem iso_refl (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem iso_symm {V U : WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, h1, h2⟩ := h
  have c : ∀ A B : LocalCorrespondence.Mat n, B * X.val = X.val * A → A * (X⁻¹).val = (X⁻¹).val * B := fun A B e => by
    calc A * (X⁻¹).val = (X⁻¹).val * (X.val * A) * (X⁻¹).val := by rw [← mul_assoc (X⁻¹).val, Units.inv_mul, one_mul]
      _ = (X⁻¹).val * B := by rw [← e, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  exact ⟨X⁻¹, c _ _ h1, fun w => c _ _ (h2 w)⟩

theorem iso_trans {V U T : WD x n} (a : V.Iso U) (b : U.Iso T) : V.Iso T := by
  obtain ⟨X, h1, h2⟩ := a
  obtain ⟨Y, k1, k2⟩ := b
  refine ⟨Y * X, ?_, fun w => ?_⟩ <;> simp only [Units.val_mul]
  · rw [← mul_assoc, k1, mul_assoc, h1, mul_assoc]
  · rw [← mul_assoc, k2, mul_assoc, h2, mul_assoc]

theorem iso_det {V U : WD x n} (h : V.Iso U) (w : x.W) : (V.ρ w).det = (U.ρ w).det := by
  obtain ⟨X, -, h2⟩ := h
  have e := congrArg Matrix.det (h2 w)
  rw [det_mul, det_mul, mul_comm] at e
  exact (mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero e).symm

theorem iso_tr {V U : WD x n} (h : V.Iso U) (w : x.W) : V.tr w = U.tr w := by
  obtain ⟨X, -, h2⟩ := h
  have e : U.ρ w = X.val * V.ρ w * (X⁻¹).val := by rw [← h2, mul_assoc, Units.mul_inv, mul_one]
  simp only [WD.tr]
  rw [e, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

theorem iso_unr {V U : WD x n} (h : V.Iso U) (hV : V.Unr) : U.Unr := by
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨N0, i0⟩ := hV
  have c : ∀ A B : LocalCorrespondence.Mat n, B * X.val = X.val * A → B = X.val * A * (X⁻¹).val := fun A B e => by
    rw [← e, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨by rw [c _ _ h1, N0, mul_zero, zero_mul], ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_⟩
  rw [c _ _ (h2 w), ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero i0 hw, mul_one, Units.mul_inv]

theorem nrm_zero (z : ℂ) {w : x.W} (h : LocalCorrespondence.LF.deg w = 0) : LocalCorrespondence.LF.nrm z w = 1 := by
  simp [LocalCorrespondence.LF.nrm, h]

theorem nrm_frob (z : ℂ) {w : x.W} {m : ℕ} (h : LocalCorrespondence.LF.deg w = -(m : ℤ)) :
    LocalCorrespondence.LF.nrm z w = (x.q : ℂ) ^ (-(z * m)) := by
  simp [LocalCorrespondence.LF.nrm, h]
  try ring_nf

theorem nrm_sum {ι : Type} (s : Finset ι) (z : ι → ℂ) (w : x.W) :
    ∏ i ∈ s, LocalCorrespondence.LF.nrm (z i) w = LocalCorrespondence.LF.nrm (∑ i ∈ s, z i) w := by
  have h1 : x.q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 x.v.ne_bot
  induction s using Finset.induction_on with
  | empty => simp [LocalCorrespondence.LF.nrm]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    simp only [LocalCorrespondence.LF.nrm, mul_add, add_mul]
    rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.2 h1)]

theorem nrm_pow (z : ℂ) (m : ℕ) (w : x.W) : LocalCorrespondence.LF.nrm z w ^ m = LocalCorrespondence.LF.nrm ((m : ℂ) * z) w := by
  have := nrm_sum (Finset.range m) (fun _ => z) w
  simpa using this

theorem sum_iso {V V' : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n} (hi : ∀ i, (V i).Iso (V' i))
    (h : WD.IsSum V' s U) : WD.IsSum V s U := by
  choose X h1 h2 using hi
  obtain ⟨hn, j, hj, hw⟩ := h
  refine ⟨hn, fun i => j i * (X i).val, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [← hj]
    refine iSup_congr fun i => ?_
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_eq_top.2, Submodule.map_top]
    exact Matrix.mulVec_surjective_iff_isUnit.2 (X i).isUnit
  · rw [← Matrix.mul_assoc, (hw i).1, Matrix.mul_assoc, h1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, (hw i).2 w, Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_assoc]

theorem sum_mat {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n} (h : WD.IsSum V s U) :
    ∃ (e : (Σ i, Fin (d i)) ≃ Fin n) (M : LocalCorrespondence.Mat n), IsUnit M ∧ ∀ w, U.ρ w * M =
      M * (Matrix.blockDiagonal' fun i => LocalCorrespondence.LF.nrm (s i) w • (V i).ρ w).submatrix e.symm e.symm := by
  obtain ⟨hn, j, hj, hw⟩ := h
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
  refine ⟨e, M, Matrix.mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 hs), fun w => ?_⟩
  let D : Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ := Matrix.blockDiagonal' fun i => LocalCorrespondence.LF.nrm (s i) w • (V i).ρ w
  have h1 : U.ρ w * J = J * D := by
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
  rw [show M * D.submatrix e.symm e.symm = (J * D).submatrix id e.symm from Matrix.submatrix_mul_equiv _ _ _ _ _, ← h1]
  rfl

theorem det_bd (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) : (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1; ext a b
  exact Matrix.blockDiagonal'_apply_eq M i a b

theorem sum_det {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n} (h : WD.IsSum V s U) (w : x.W) :
    (U.ρ w).det = ∏ i, LocalCorrespondence.LF.nrm (s i) w ^ d i * ((V i).ρ w).det := by
  obtain ⟨e, M, hM, hw⟩ := sum_mat h
  have := congrArg Matrix.det (hw w)
  rw [det_mul, det_mul, mul_comm] at this
  rw [mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det M).1 hM).ne_zero this, Matrix.det_submatrix_equiv_self,
    det_bd]
  simp [Matrix.det_smul]

theorem sum_unr {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n} (h : WD.IsSum V s U)
    (hV : ∀ i, (V i).Unr) : U.Unr := by
  refine ⟨?_, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_⟩
  · obtain ⟨hn, j, hj, hw⟩ := h
    have : U.N.mulVecLin = 0 := by
      rw [← LinearMap.ker_eq_top, eq_top_iff, ← hj, iSup_le_iff]
      rintro i _ ⟨a, rfl⟩
      have e := (hw i).1
      rw [(hV i).1, Matrix.mul_zero] at e
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, e, Matrix.zero_mulVec]
    exact Matrix.toLin'.injective (by rw [Matrix.toLin'_apply', this, map_zero])
  · obtain ⟨e, M, hM, hM'⟩ := sum_mat h
    have hD : (fun i => LocalCorrespondence.LF.nrm (s i) w • (V i).ρ w) = fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      funext i
      rw [nrm_zero _ hw, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero (hV i).2 hw, one_smul]
    have := hM' w
    rw [hD, show (Matrix.blockDiagonal' fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) = 1 from Matrix.blockDiagonal'_one,
      Matrix.submatrix_one_equiv, mul_one] at this
    exact hM.mul_right_cancel (this.trans (one_mul M).symm)

theorem unr_tr {V : WD x n} (hV : V.Unr) {Φ w : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {m : ℕ} (hw : LocalCorrespondence.LF.deg w = -(m : ℤ)) :
    V.tr w = ps ((V.ρ Φ).charpoly.roots) m := by
  obtain ⟨R, -, -, htr, -, hR⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.eigs hV.2 hΦ
  have h0 : LocalCorrespondence.LF.deg ((Φ ^ m)⁻¹ * w) = 0 := by
    rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.deg_mul, ← zpow_natCast, ← _root_.zpow_neg, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.deg_zpow, hΦ, hw]; ring
  have e : V.ρ w = V.ρ (Φ ^ m) := by
    conv_lhs => rw [show w = Φ ^ m * ((Φ ^ m)⁻¹ * w) from (mul_inv_cancel_left _ _).symm]
    rw [map_mul, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hV.2 h0, mul_one]
  rw [hR, ← htr m]
  simp only [WD.tr, e]

end ArtinGaloisProofs.e_comp
