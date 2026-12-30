import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.IsomorphismInvariance
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open LocalCorrespondence
open scoped Matrix

variable {x : LF} {n : ℕ}

lemma cancel_left {P Q L R : Mat n} (hQP : Q * P = 1) (h : P * L = P * R) : L = R := by
  rw [← Matrix.one_mul L, ← hQP, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

lemma rho_inv (V : WD x n) (w : x.W) : (V.ρ w⁻¹)ᵀ * (V.ρ w)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]

lemma inv_conj (X : GL (Fin n) ℂ) {A A' : Mat n} (h : A' * X.val = X.val * A) :
    (X⁻¹).val * A' = A * (X⁻¹).val := by
  calc (X⁻¹).val * A' = (X⁻¹).val * (A' * X.val) * (X⁻¹).val := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]
    _ = A * (X⁻¹).val := by rw [h, ← Matrix.mul_assoc, inv_val_mul, Matrix.one_mul]

def transposeInverse₂ (X : GL (Fin n) ℂ) : GL (Fin n) ℂ :=
  ⟨(X⁻¹).valᵀ, X.valᵀ, by rw [← Matrix.transpose_mul, val_mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, inv_val_mul, Matrix.transpose_one]⟩

lemma dual_iso {V V2 U U2 : WD x n} (hV : V.Iso V2) (hU : V.IsDual U) (hU2 : V2.IsDual U2) : U.Iso U2 := by
  obtain ⟨X, hXN, hXρ⟩ := hV
  obtain ⟨B, hBN, hBρ⟩ := hU
  obtain ⟨B2, hB2N, hB2ρ⟩ := hU2
  refine ⟨B2⁻¹ * transposeInverse₂ X * B, ?_, fun w => ?_⟩
  ·
    have hN2 : U2.N = -((B2⁻¹).val * V2.Nᵀ * B2.val) := by
      rw [Matrix.mul_assoc, hB2N, Matrix.mul_neg, ← Matrix.mul_assoc, inv_val_mul, Matrix.one_mul, neg_neg]
    have hxi : (X⁻¹).val * V2.N = V.N * (X⁻¹).val := inv_conj X hXN
    simp only [Units.val_mul, transposeInverse₂]
    rw [hN2]
    have : V2.Nᵀ * (X⁻¹).valᵀ = (X⁻¹).valᵀ * V.Nᵀ := by
      rw [← Matrix.transpose_mul, hxi, Matrix.transpose_mul]
    calc -((B2⁻¹).val * V2.Nᵀ * B2.val) * ((B2⁻¹).val * (X⁻¹).valᵀ * B.val)
        = -((B2⁻¹).val * (V2.Nᵀ * (X⁻¹).valᵀ) * B.val) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc B2.val, val_mul_inv, Matrix.one_mul]
      _ = (B2⁻¹).val * (X⁻¹).valᵀ * B.val * U.N := by
          rw [this]; simp only [Matrix.mul_assoc]; rw [hBN, Matrix.mul_neg, Matrix.mul_neg, neg_neg]
  · have hxi : (X⁻¹).val * V2.ρ w = V.ρ w * (X⁻¹).val := inv_conj X (hXρ w)
    simp only [Units.val_mul, transposeInverse₂]
    refine cancel_left (P := (V2.ρ w)ᵀ * B2.val) (Q := (B2⁻¹).val * (V2.ρ w⁻¹)ᵀ) ?_ ?_
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V2.ρ w⁻¹)ᵀ, rho_inv, Matrix.one_mul, inv_val_mul]
    · have e1 : (V2.ρ w)ᵀ * B2.val * (U2.ρ w * ((B2⁻¹).val * (X⁻¹).valᵀ * B.val)) = (X⁻¹).valᵀ * B.val := by
        rw [← Matrix.mul_assoc, hB2ρ w, ← Matrix.mul_assoc, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
      have e2 : (V2.ρ w)ᵀ * B2.val * ((B2⁻¹).val * (X⁻¹).valᵀ * B.val * U.ρ w) = (X⁻¹).valᵀ * B.val := by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (V2.ρ w)ᵀ B2.val, val_mul_inv, Matrix.mul_one, ← Matrix.transpose_mul, hxi,
          Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (V.ρ w)ᵀ, hBρ w]
      rw [e1, e2]

end ArtinGaloisProofs.LocalFactorComparisonTwist
