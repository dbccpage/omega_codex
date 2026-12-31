import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.TwistedConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.SignConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.SymmetricDiagonalization
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
open ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section embl
variable {n : ℕ} {A : Type} [CommRing A]

theorem emb_one : emb 1 (1 : GL (Fin n) A) = 1 := by
  simp [emb, invTranspose_one₃, Matrix.fromBlocks_one]

theorem emb_one_inj {X : GL (Fin n) A} (h : emb 1 X = 1) : X = 1 := by
  have := congrArg Matrix.toBlocks₁₁ h
  simp only [emb, if_true, Matrix.toBlocks_fromBlocks₁₁] at this
  rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁] at this
  exact Units.ext this

theorem emb_neg_inj {X Y : GL (Fin n) A} (h : emb (-1) X = emb (-1) Y) : X = Y := by
  have := congrArg Matrix.toBlocks₁₂ h
  simp only [emb, if_neg neg_ne_one, Matrix.toBlocks_fromBlocks₁₂] at this
  exact Units.ext this

theorem invol_pow {M : Type} [Monoid M] {σ τ : M} (hσ : σ * σ = 1) (hτ : τ * τ = 1) (k : ℕ) :
    σ * (σ * τ) ^ k * σ * (σ * τ) ^ k = 1 := by
  have h1 : ∀ k : ℕ, σ * (σ * τ) ^ k * σ = (τ * σ) ^ k := by
    intro k
    induction k with
    | zero => simp [hσ]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [mul_assoc]
  have h2 : (τ * σ) * (σ * τ) = 1 := by rw [mul_assoc, ← mul_assoc σ σ, hσ, one_mul, hτ]
  have h3 : (σ * τ) * (τ * σ) = 1 := by rw [mul_assoc, ← mul_assoc τ τ, hτ, one_mul, hσ]
  have hc : Commute (τ * σ) (σ * τ) := h2.trans h3.symm
  rw [h1, ← hc.mul_pow, h2, one_pow]
end embl

section isZeroOffBlockDiag₂
variable {K : Type} [NormedField K] {p : ℕ}

theorem blk_comm {s : Fin p → Bool} {Y : Matrix (Fin p) (Fin p) K} (hY : Blk s Y) (d : Fin p → K)
    (hd : ∀ i j, s i = s j → d i = d j) : Matrix.diagonal d * Y = Y * Matrix.diagonal d := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : s i = s j
  · rw [hd i j h, mul_comm]
  · rw [hY i j h, mul_zero, zero_mul]
end isZeroOffBlockDiag₂
end ArtinGaloisProofs.SchurConjugationElimination
