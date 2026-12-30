import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
open ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section emb
variable {n : ℕ} {A : Type} [CommRing A]

theorem invTranspose_val_eq_transpose_inv (X : GL (Fin n) A) : (inverseTranspose₆ X).val = (X⁻¹).valᵀ := rfl

theorem invTranspose_mul₅ (X Y : GL (Fin n) A) : inverseTranspose₆ (X * Y) = inverseTranspose₆ X * inverseTranspose₆ Y := Units.ext (by
  simp only [invTranspose_val_eq_transpose_inv, mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

theorem invTranspose_invTranspose₆ (X : GL (Fin n) A) : inverseTranspose₆ (inverseTranspose₆ X) = X := Units.ext (by
  show (inverseTranspose₆ X)⁻¹.valᵀ = X.val
  show (X.valᵀ)ᵀ = X.val
  rw [Matrix.transpose_transpose])

theorem invTranspose_one₃ : inverseTranspose₆ (1 : GL (Fin n) A) = 1 := Units.ext (by simp [invTranspose_val_eq_transpose_inv])

theorem invTranspose_inv₄ (X : GL (Fin n) A) : inverseTranspose₆ X⁻¹ = (inverseTranspose₆ X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← invTranspose_mul₅, inv_mul_cancel, invTranspose_one₃]

theorem neg_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

theorem th_one (X : GL (Fin n) A) : th 1 X = X := if_pos rfl
theorem th_neg (X : GL (Fin n) A) : th (-1) X = inverseTranspose₆ X := if_neg neg_ne_one

theorem th_mul (u : ℤˣ) (X Y : GL (Fin n) A) : th u (X * Y) = th u X * th u Y := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [th_one]
  · simp [th_neg, invTranspose_mul₅]

theorem th_inv (u : ℤˣ) (X : GL (Fin n) A) : th u X⁻¹ = (th u X)⁻¹ := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [th_one]
  · simp [th_neg, invTranspose_inv₄]

theorem th_th (u v : ℤˣ) (X : GL (Fin n) A) : th u (th v X) = th (u * v) X := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · simp [th_one]
  · simp [th_one]
  · simp [th_one, th_neg]
  · simp [th_neg, invTranspose_invTranspose₆, th_one]

def emb (u : ℤˣ) (X : GL (Fin n) A) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A :=
  if u = 1 then Matrix.fromBlocks X.val 0 0 (inverseTranspose₆ X).val else Matrix.fromBlocks 0 X.val (inverseTranspose₆ X).val 0

theorem emb_mul (u v : ℤˣ) (X Y : GL (Fin n) A) : emb (u * v) (X * th u Y) = emb u X * emb v Y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · simp [emb, th_one, invTranspose_mul₅, Matrix.fromBlocks_multiply]
  · simp [emb, th_one, invTranspose_mul₅, Matrix.fromBlocks_multiply, neg_ne_one]
  · simp [emb, th_neg, invTranspose_mul₅, invTranspose_invTranspose₆, Matrix.fromBlocks_multiply, neg_ne_one]
  · simp [emb, th_neg, invTranspose_mul₅, invTranspose_invTranspose₆, Matrix.fromBlocks_multiply, neg_ne_one]

theorem GHom.conj {Γ : Type} [Group Γ] {η : Γ → ℤˣ} {H : Subgroup Γ} {ρ : Γ → GL (Fin n) A}
    (hη : ∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) (h : IsTwistedGroupHom η H ρ) (Z : GL (Fin n) A) :
    IsTwistedGroupHom η H (fun g => Z * ρ g * th (η g) Z⁻¹) := by
  intro a ha b hb
  simp only
  rw [h a ha b hb, hη a ha b hb]
  simp only [th_mul, th_th, th_inv]
  group
end emb
end ArtinGaloisProofs.SchurConjugationElimination
