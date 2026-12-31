import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.MinkowskiShortFrame
import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.SymplecticBasis
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g : ℕ}

noncomputable def credBlk {K : Type} [Field K] (B X : Mat K g) : Mat K (g + g) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks B 0 (-(X * B)) (B⁻¹)ᵀ)

theorem credBlk_isSp {K : Type} [Field K] {B X : Mat K g} (hX : Xᵀ = X) (hB : IsUnit B.det) :
    IsSymplecticMatrix (credBlk B X) := by
  unfold IsSymplecticMatrix credBlk StandardAlternatingMatrix₂
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  congr 1
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  have h1 : Bᵀ * (B⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hB, Matrix.transpose_one]
  have h2 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hB
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_one, Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_transpose,
    neg_neg, Matrix.transpose_mul, hX, h1, h2]
  congr 1
  · rw [Matrix.mul_assoc]; exact add_neg_cancel _
  · rw [neg_zero, add_zero]

theorem cred_Po_eq (Ω : Mat ℂ g) : NormalizedPeriodMatrix Ω = (fromCols Ω (1 : Mat ℂ g)).submatrix id finSumFinEquiv.symm := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with k | k
  · simp [NormalizedPeriodMatrix, Fin.append_left]
  · simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, id, fromCols_apply_inr]
    rw [finSumFinEquiv_apply_right]
    simp only [NormalizedPeriodMatrix, Matrix.of_apply, Fin.append_right, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem cred_fromCols_mul {K : Type} [Field K] (Ω P Q R S : Mat K g) :
    fromCols Ω (1 : Mat K g) * fromBlocks P Q R S = fromCols (Ω * P + R) (Ω * Q + S) := by
  have := fromCols_mul_fromBlocks Ω (1 : Matrix (Fin g) (Fin g) K) P Q R S
  rw [Matrix.one_mul, Matrix.one_mul] at this
  exact this

theorem cred_per_of {T : Mat ℂ (g + g)} {A L R : Mat ℂ g} (hA : IsUnit A)
    (h : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T = A * (fromCols L R).submatrix id finSumFinEquiv.symm) :
    per T = R⁻¹ * L := by
  unfold per
  rw [h]
  have h1 : (A * (fromCols L R).submatrix id finSumFinEquiv.symm).submatrix id (Fin.natAdd g)
      = A * R := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, finSumFinEquiv_symm_apply_natAdd,
      fromCols_apply_inr]
  have h2 : (A * (fromCols L R).submatrix id finSumFinEquiv.symm).submatrix id (Fin.castAdd g)
      = A * L := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, finSumFinEquiv_symm_apply_castAdd,
      fromCols_apply_inl]
  rw [h1, h2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]

theorem cred_per_blk {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) {B X : Mat ℂ g} (hB : IsUnit B.det) :
    per (cx s * credBlk B X) = Bᵀ * (per (cx s) - X) * B := by
  obtain ⟨A, hA, hf⟩ := InU.factor (⟨s, hs, Sim.refl _⟩ : InU (cx s))
  have : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (cx s * credBlk B X)
      = A * (fromCols ((per (cx s) - X) * B) (B⁻¹)ᵀ).submatrix id finSumFinEquiv.symm := by
    rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, cred_Po_eq, credBlk, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, cred_fromCols_mul]
    congr 3
    · rw [Matrix.sub_mul, sub_eq_add_neg]
    · rw [Matrix.mul_zero, zero_add]
  rw [cred_per_of hA this, Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _
    (by rw [Matrix.det_transpose]; exact hB), Matrix.mul_assoc]

theorem credBlk_map {K L : Type} [Field K] [Field L] (f : K →+* L) (B X : Mat K g)
    (hinv : (B⁻¹).map f = (B.map f)⁻¹) :
    (credBlk B X).map f = credBlk (B.map f) (X.map f) := by
  unfold credBlk
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, fromBlocks_map]
  simp [Matrix.map_mul, Matrix.map_neg]
  rw [Matrix.transpose_map, hinv]

theorem cred_cx_qr_blk (B X : Mat ℚ g) :
    cx (qr (credBlk B X)) = credBlk (cx (qr B)) (cx (qr X)) := by
  have hq : qr (credBlk B X) = credBlk (qr B) (qr X) := by
    have := credBlk_map (Rat.castHom ℝ) B X (by
      have := qr_inv B; simpa [qr] using this)
    simpa [qr] using this
  rw [hq]
  have e : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
  have := credBlk_map (Complex.ofRealHom) (qr B) (qr X) (by
    have := complexifyMatrix_inv (qr B); simpa [cx, e] using this)
  simpa [cx, e] using this

end MumfordTateTateForms
