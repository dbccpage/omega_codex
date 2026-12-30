module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Symplectic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma map_intCast_mul (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map ((↑) : ℤ → ℂ) = X.map (↑) * Y.map (↑) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_intCast_add (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X + Y).map ((↑) : ℤ → ℂ) = X.map (↑) + Y.map (↑) :=
  Matrix.map_add _ Int.cast_add X Y

private lemma toBlocks₁₁_mul (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₁ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocks₁₂_mul (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₂ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocks₂₁_mul (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₁ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocks₂₂_mul (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₂ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma blockRow_mul (P Q : Matrix (Fin g) (Fin g) ℤ) (γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hM : IsUnit (mobiusDenom γ₁ τ).det) :
    (P * γ₁.toBlocks₁₁ + Q * γ₁.toBlocks₂₁).map ((↑) : ℤ → ℂ) * τ
        + (P * γ₁.toBlocks₁₂ + Q * γ₁.toBlocks₂₂).map ((↑) : ℤ → ℂ)
      = (P.map (↑) * mobius γ₁ τ + Q.map (↑)) * mobiusDenom γ₁ τ := by
  have e : P.map ((↑) : ℤ → ℂ) * mobius γ₁ τ * mobiusDenom γ₁ τ
      = P.map (↑) * (γ₁.toBlocks₁₁.map (↑) * τ + γ₁.toBlocks₁₂.map (↑)) := by
    rw [mobius, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  rw [Matrix.add_mul, e, mobiusDenom]
  simp only [map_intCast_add, map_intCast_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem mobius_mul {γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ₁ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    mobius (γ₂ * γ₁) τ = mobius γ₂ (mobius γ₁ τ) := by
  have hM : IsUnit (mobiusDenom γ₁ τ).det := (det_mobiusDenom_ne_zero hγ₁ hτ).isUnit
  have hnum : (γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (γ₂ * γ₁).toBlocks₁₂.map (↑)
      = (γ₂.toBlocks₁₁.map (↑) * mobius γ₁ τ + γ₂.toBlocks₁₂.map (↑)) * mobiusDenom γ₁ τ := by
    rw [toBlocks₁₁_mul, toBlocks₁₂_mul]
    exact blockRow_mul _ _ γ₁ τ hM
  have hden : mobiusDenom (γ₂ * γ₁) τ = mobiusDenom γ₂ (mobius γ₁ τ) * mobiusDenom γ₁ τ := by
    rw [mobiusDenom, mobiusDenom, toBlocks₂₁_mul, toBlocks₂₂_mul]
    exact blockRow_mul _ _ γ₁ τ hM
  have e : mobius (γ₂ * γ₁) τ = ((γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ
      + (γ₂ * γ₁).toBlocks₁₂.map (↑)) * (mobiusDenom (γ₂ * γ₁) τ)⁻¹ := rfl
  rw [e, hnum, hden, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (mobiusDenom γ₁ τ),
    mul_nonsing_inv _ hM, Matrix.one_mul]
  rfl

end AbcNumberFields.ThetaHeights
