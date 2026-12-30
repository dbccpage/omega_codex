import Gln.AnabelianGeometry.TeichmullerForms.Siegel.E8TensorConstruction
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Products

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.ConjugateTorus
open Matrix Galois
open AbelianUniformBounds (ProfiniteIntegerRing)
open scoped Kronecker

variable {n : Type} [DecidableEq n] {R : Type*} [CommRing R]

variable (n) in
def scaling (E : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (n × Fin 8 ⊕ n × Fin 8) (n × Fin 8 ⊕ n × Fin 8) ℤ :=
  fromBlocks (1 ⊗ₖ E) 0 0 1

theorem ofInt_scaling (E) : ofInt R (scaling n E) = fromBlocks (1 ⊗ₖ E.map (↑)) 0 0 1 := by
  ext (i | i) (j | j) <;> simp [scaling, one_apply]

variable [Fintype n] {σ : ℂ ≃+* ℂ} {τ τ' : Matrix n n ℂ}

theorem powMatrix_mul_scaling (u : Matrix (n ⊕ n) (n ⊕ n) R) :
    powMatrix (Fin 8) u * ofInt R (scaling n e8Inv) = ofInt R (scaling n e8Inv) * e8Matrix u := by
  have : powMatrix (Fin 8) u =
      fromBlocks (u.toBlocks₁₁ ⊗ₖ 1) (u.toBlocks₁₂ ⊗ₖ 1) (u.toBlocks₂₁ ⊗ₖ 1) (u.toBlocks₂₂ ⊗ₖ 1) := by
    simp only [kronecker_one]
    ext (i | i) (j | j) <;> rfl
  simp [this, ofInt_scaling, e8Matrix_apply, fromBlocks_multiply, ← mul_kronecker_mul, e8Inv_mul_e8]

theorem scaling_mul_scaling : ofInt R (scaling n e8) * ofInt R (scaling n e8Inv) = 1 := by
  simp [ofInt_scaling, fromBlocks_multiply, ← mul_kronecker_mul, e8_mul_e8Inv]

omit [DecidableEq n] in
theorem isSimilitude_of_padic {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ} (h : IsSimilitude 1 (ofInt ℤ_[2] γ)) :
    IsSimilitude 1 γ := by
  let f := Int.castRingHom ℤ_[2]
  have hf (y) : ofInt ℤ_[2] γ *ᵥ (f ∘ y) = f ∘ (γ *ᵥ y) := (Theta.comp_mulVec f γ y).symm
  refine ⟨fun y z => ?_, fun y => ?_⟩
  · have := h.pairing_eq (f ∘ y) (f ∘ z)
    rw [hf, hf, ← Theta.map_pairing, ← Theta.map_pairing] at this
    simpa using this
  · have := h.two_dvd (f ∘ y)
    rw [hf, ← Theta.map_splitForm, ← Theta.map_splitForm] at this
    exact (PadicInt.pow_p_dvd_int_iff (p := 2) 1 _).1 (by simpa using this)

variable {u : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing}

theorem exists_isConjugate_e8Period (h : IsConjugate σ τ τ' u) :
    ∃ γ, IsSimilitude 1 γ ∧ IsConjugate σ (e8Period τ) (moebius γ (e8Period τ')) (ofInt ProfiniteIntegerRing γ * e8Matrix u) := by
  obtain ⟨τ'', w, H⟩ := exists_isConjugate σ (e8Period_mem h.source)
  have h8 : IsConjugate σ (τ ⊗ₖ 1) (τ' ⊗ₖ 1) (powMatrix (Fin 8) u) := by
    rw [kronecker_one, kronecker_one]
    exact h.pow 7
  obtain ⟨A, hA, hw⟩ := h8.exists_hom H (A := scaling n e8) <| commute_of_period h8.source H.source 1 <| by
    simp [ofInt_scaling, fromBlocks_mul_fromRows, ← mul_kronecker_mul, e8Period_apply]
  have hB := commute_of_period (A := scaling n e8Inv) (e8Period_mem h.target) h8.target 1 <| by
    simp [ofInt_scaling, fromBlocks_mul_fromRows, ← mul_kronecker_mul, e8Period_apply, e8Inv_mul_e8]
  obtain ⟨γ, hγ, rfl⟩ : ∃ γ, IsHom (e8Period τ') τ'' γ ∧ w = ofInt ProfiniteIntegerRing γ * e8Matrix u := by
    refine ⟨A * scaling n e8Inv, ?_, ?_⟩
    · rw [IsHom, ofInt_mul, mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
    · rw [ofInt_mul, mul_assoc, ← powMatrix_mul_scaling, ← mul_assoc, ← hw, mul_assoc, scaling_mul_scaling, mul_one]
  have hu := isSimilitude_e8Matrix (h.isSimilitude 2).pairing_eq
  have hs := (H.isSimilitude 2).mul hu.inv
  rw [mul_inv_cancel, Matrix.map_mul, ofInt_map, e8Matrix_map,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hu.isUnit)] at hs
  have hs := isSimilitude_of_padic hs
  exact ⟨γ, hs, by rwa [moebius_eq_of_commute (e8Period_mem h.target) H.target hs.pairing_eq hγ]⟩

theorem exists_conj_e8Theta (p : ℕ) [Fact p.Prime] (h : IsConjugate σ τ τ' u) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ w, σ ∘ e8Theta τ w = κ • e8Theta τ' (u.map (toPadic p) * w) := by
  obtain ⟨γ, hγ, H⟩ := exists_isConjugate_e8Period h
  obtain ⟨κ, h0, k⟩ := H.padic p
  obtain ⟨-, κ', h0', -, -, k'⟩ := transformation p _ γ hγ _ (e8Period_mem h.target)
  refine ⟨κ * κ', mul_ne_zero h0 h0', fun w => funext fun y => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, e8Theta_mul, e8Theta, e8Theta, k, mul_assoc, ← k',
    Matrix.map_mul, ofInt_map, e8Matrix_map, Theta.act_mul]
  rfl

end MainClauses.AnabelianReciprocity.Forms.Siegel.ConjugateTorus
