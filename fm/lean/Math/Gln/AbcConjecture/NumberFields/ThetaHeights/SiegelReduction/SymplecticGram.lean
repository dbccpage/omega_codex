module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Symplectic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def symplecticGram (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℝ :=
  let C := γ.toBlocks₂₁.map ((↑) : ℤ → ℝ)
  let D := γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)
  let X := τ.map Complex.re
  let Y := τ.map Complex.im
  (C * X + D) * Y⁻¹ * (C * X + D)ᵀ + C * Y * Cᵀ

theorem toBlocks₂₁_mul_transpose_toBlocks₂₂ {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ := by
  have h := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at h
  simpa using h.2.1

private lemma conjTranspose_map_ofReal (P : Matrix (Fin g) (Fin g) ℝ) :
    (P.map ((↑) : ℝ → ℂ))ᴴ = Pᵀ.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [conjTranspose_apply]

theorem mul_inv_mul_conjTranspose_eq_gram {C D X Y : Matrix (Fin g) (Fin g) ℝ} (hX : Xᵀ = X)
    (hY : Yᵀ = Y) (hYdet : IsUnit Y.det) (hCD : C * Dᵀ = D * Cᵀ) :
    ((C * X + D).map ((↑) : ℝ → ℂ) + I • (C * Y).map ((↑) : ℝ → ℂ)) * Y⁻¹.map ((↑) : ℝ → ℂ) *
        ((C * X + D).map ((↑) : ℝ → ℂ) + I • (C * Y).map ((↑) : ℝ → ℂ))ᴴ =
      ((C * X + D) * Y⁻¹ * (C * X + D)ᵀ + C * Y * Cᵀ).map ((↑) : ℝ → ℂ) := by
  set P := C * X + D with hP
  have h1 : C * Y * Y⁻¹ * (C * Y)ᵀ = C * Y * Cᵀ := by
    rw [Matrix.mul_assoc C Y, mul_nonsing_inv Y hYdet, Matrix.mul_one, transpose_mul, hY, ← Matrix.mul_assoc]
  have h2 : C * Y * Y⁻¹ * Pᵀ = P * Y⁻¹ * (C * Y)ᵀ := by
    rw [Matrix.mul_assoc C Y, mul_nonsing_inv Y hYdet, Matrix.mul_one, transpose_mul, hY,
      Matrix.mul_assoc P, ← Matrix.mul_assoc Y⁻¹ Y, nonsing_inv_mul Y hYdet, Matrix.one_mul, hP, transpose_add, transpose_mul,
      hX, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  let f := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hf : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ((↑) : ℝ → ℂ) = f A := fun _ => rfl
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_map_ofReal, conjTranspose_map_ofReal]
  simp only [hf, star_def, conj_I]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, map_add, h1, h2]
  simp only [smul_add, smul_smul, neg_smul, one_smul, I_mul_I, neg_mul, neg_neg]
  abel

private lemma mobiusDenom_eq_re_add_im (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    mobiusDenom γ τ =
      (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * τ.map Complex.re + γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) +
        I • (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * τ.map Complex.im).map ((↑) : ℝ → ℂ) := by
  let f := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hf : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ((↑) : ℝ → ℂ) = f A := fun _ => rfl
  simp only [hf, map_add, map_mul]
  have hC : f (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ)) = γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) := by
    ext i j; simp [f]
  have hD : f (γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)) = γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) := by
    ext i j; simp [f]
  have hτ : f (τ.map Complex.re) + I • f (τ.map Complex.im) = τ := by
    ext i j; simp [f, mul_comm I, Complex.re_add_im]
  rw [hC, hD, ← hτ, mobiusDenom, Matrix.mul_add, Matrix.mul_smul, hτ]
  abel

theorem norm_det_mobiusDenom_sq {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ‖(mobiusDenom γ τ).det‖ ^ 2 = (τ.map Complex.im).det * (symplecticGram γ τ).det := by
  obtain ⟨hsymm, hpos⟩ := hτ
  have hX : (τ.map Complex.re)ᵀ = τ.map Complex.re := by rw [← transpose_map, hsymm.eq]
  have hY : (τ.map Complex.im)ᵀ = τ.map Complex.im := by rw [← transpose_map, hsymm.eq]
  have hYpos := hpos.det_pos
  have hYdet : IsUnit (τ.map Complex.im).det := hYpos.ne'.isUnit
  have hCD : γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₂.map ((↑) : ℤ → ℝ))ᵀ =
      γ.toBlocks₂₂.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ))ᵀ := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix (toBlocks₂₁_mul_transpose_toBlocks₂₂ hγ)
    rw [map_mul, map_mul] at this
    simpa [transpose_map] using this
  have hG := congrArg det (mul_inv_mul_conjTranspose_eq_gram hX hY hYdet hCD)
  rw [← mobiusDenom_eq_re_add_im] at hG
  rw [det_mul, det_mul, det_conjTranspose] at hG
  have hdet : ∀ A : Matrix (Fin g) (Fin g) ℝ, (A.map ((↑) : ℝ → ℂ)).det = ((A.det : ℝ) : ℂ) :=
    fun A => (Complex.ofRealHom.map_det A).symm
  rw [hdet, hdet, det_nonsing_inv, Ring.inverse_eq_inv'] at hG
  have hne : (((τ.map Complex.im).det : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hYpos.ne'
  apply Complex.ofReal_injective
  rw [ofReal_pow, ← mul_conj', ofReal_mul]
  unfold symplecticGram
  rw [← hG, ofReal_inv]
  field_simp
  rfl

end AbcNumberFields.ThetaHeights
