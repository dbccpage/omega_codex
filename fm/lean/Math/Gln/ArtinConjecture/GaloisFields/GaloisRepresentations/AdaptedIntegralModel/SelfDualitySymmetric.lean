import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.IndexTwoExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section symX
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} [NeZero n] {Γ₀ : Type} [Group Γ₀]

theorem sym_X (hn : Odd n) (h2 : (2 : K) ≠ 0) (H : Subgroup Γ₀) (r : Γ₀ → GL (Fin n) K)
    (hr : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b)
    (hI : ∀ V : Submodule K (Fin n → K), (∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (c : Γ₀) (hcc : c * c = 1) (hcH : ∀ g ∈ H, c * g * c⁻¹ ∈ H) (X : GL (Fin n) K)
    (hX : ∀ g ∈ H, r (c * g * c⁻¹) = X * inverseTranspose₆ (r g) * X⁻¹) : X * inverseTranspose₆ X = 1 := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  set N := X * inverseTranspose₆ X with hN
  have key : ∀ g ∈ H, r g * N = N * r g := fun g hg => by
    have e1 : g = c * (c * g * c⁻¹) * c⁻¹ := by
      rw [hci, show c * (c * g * c) * c = (c * c) * g * (c * c) from (by group), hcc]; group
    have e2 : r g = X * inverseTranspose₆ (X * inverseTranspose₆ (r g) * X⁻¹) * X⁻¹ := by
      conv_lhs => rw [e1]
      rw [hX _ (hcH g hg), hX g hg]
    rw [invTranspose_mul₅, invTranspose_mul₅, invTranspose_invTranspose₆, invTranspose_inv₄] at e2
    rw [hN]
    conv_lhs => rw [e2]
    group
  obtain ⟨a, ha⟩ := schur H r hI N.val fun g hg => by rw [← Units.val_mul, ← Units.val_mul, key g hg]
  have hXT : (X⁻¹).valᵀ * X.valᵀ = 1 := by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.transpose_one]
  have h1 : X.val = a • X.valᵀ := by
    have hh : N.val * X.valᵀ = X.val := by
      rw [hN, Units.val_mul, invTranspose_val_eq_transpose_inv, Matrix.mul_assoc, hXT, Matrix.mul_one]
    calc X.val = N.val * X.valᵀ := hh.symm
      _ = (a • (1 : Matrix (Fin n) (Fin n) K)) * X.valᵀ := by rw [ha]
      _ = a • X.valᵀ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h2' : X.valᵀ = a • X.val := by
    have hh := congrArg Matrix.transpose h1
    rw [Matrix.transpose_smul, Matrix.transpose_transpose] at hh
    exact hh
  have hdet : X.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit |>.ne_zero
  have hsq : a * a = 1 := by
    have : X.val = (a * a) • X.val := by rw [mul_smul, ← h2', ← h1]
    by_contra h
    have h0 : X.val = 0 := by
      have e : (a * a - 1) • X.val = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
      exact (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 h)
    exact hdet (by
      rw [h0]; haveI : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩; exact Matrix.det_zero)
  have hpow : a ^ n = 1 := by
    have : X.val.det = a ^ n * X.val.det := by
      conv_lhs => rw [h1]
      rw [Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin]
    have := mul_right_cancel₀ hdet (this.symm.trans (one_mul _).symm)
    exact this
  have ha1 : a = 1 := by
    have hm : a = 1 ∨ a = -1 := by
      have : (a - 1) * (a + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · left; exact sub_eq_zero.1 h
      · right; exact eq_neg_of_add_eq_zero_left h
    rcases hm with h | h
    · exact h
    · exfalso
      rw [h, hn.neg_one_pow] at hpow
      exact h2 (by linear_combination -hpow)
  exact Units.ext (by rw [ha, ha1, one_smul, Units.val_one])
end symX
end ArtinGaloisProofs.SchurConjugationElimination
