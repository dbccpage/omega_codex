import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.MatrixAlgebra
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineAdmissibility

section
variable {T : Type} [CommRing T] {N : ℕ} {x₀ x₁ : T}

structure AreComplementaryIdempotents (x₀ x₁ : T) : Prop where
  idem : x₀ * x₀ = x₀
  sum : x₀ + x₁ = 1

theorem AreComplementaryIdempotents.prod (h : AreComplementaryIdempotents x₀ x₁) : x₀ * x₁ = 0 := by
  have : x₁ = 1 - x₀ := eq_sub_of_add_eq' h.sum
  rw [this, mul_sub, mul_one, h.idem, sub_self]
theorem AreComplementaryIdempotents.idem' (h : AreComplementaryIdempotents x₀ x₁) : x₁ * x₁ = x₁ := by
  have : x₁ = 1 - x₀ := eq_sub_of_add_eq' h.sum
  rw [this, sub_mul, one_mul, mul_sub, mul_one, h.idem, sub_self, sub_zero]
theorem AreComplementaryIdempotents.symm (h : AreComplementaryIdempotents x₀ x₁) : AreComplementaryIdempotents x₁ x₀ := ⟨h.idem', by rw [add_comm]; exact h.sum⟩

theorem AreComplementaryIdempotents.mul (h : AreComplementaryIdempotents x₀ x₁) (A B A' B' : Matrix (Fin N) (Fin N) T) :
    (x₀ • A + x₁ • B) * (x₀ • A' + x₁ • B') = x₀ • (A * A') + x₁ • (B * B') := by
  have h01 := h.prod
  have h10 : x₁ * x₀ = 0 := by rw [mul_comm]; exact h01
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, h.idem, h.idem',
    h01, h10, zero_smul, add_zero, zero_add]

theorem AreComplementaryIdempotents.one (h : AreComplementaryIdempotents x₀ x₁) : x₀ • (1 : Matrix (Fin N) (Fin N) T) + x₁ • 1 = 1 := by
  rw [← add_smul, h.sum, one_smul]

theorem AreComplementaryIdempotents.pow (h : AreComplementaryIdempotents x₀ x₁) (A B : Matrix (Fin N) (Fin N) T) (k : ℕ) :
    (x₀ • A + x₁ • B) ^ k = x₀ • A ^ k + x₁ • B ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact h.one.symm
  | succ k ih => rw [pow_succ, ih, h.mul, ← pow_succ, ← pow_succ]

theorem AreComplementaryIdempotents.eq (h : AreComplementaryIdempotents x₀ x₁) (M : Matrix (Fin N) (Fin N) T) : x₀ • M + x₁ • M = M := by
  rw [← add_smul, h.sum, one_smul]

theorem AreComplementaryIdempotents.companionDiagonalMatrix_eq_add_smul (h : AreComplementaryIdempotents x₀ x₁) (y : T) (a : Fin N → T) (l₀ l₁ : Fin N → ℕ) :
    CompanionDiagonalMatrix x₀ x₁ y a l₀ l₁ = x₀ • (CompanionMatrixOfRow a * Matrix.diagonal (fun i => y ^ l₀ i)) +
      x₁ • Matrix.diagonal (fun i => y ^ l₁ i) := by
  rw [CompanionDiagonalMatrix, DlH, h.mul, Matrix.one_mul]
end

end ArtinAllFieldsProofs.CrystallineAdmissibility
