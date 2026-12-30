import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Hodge
open Matrix
open scoped Kronecker

variable {n : Type} [Fintype n] {A B H J P S X Y : Matrix n n ℝ}

theorem vec_kronecker_vec (hA : A.IsSymm) :
    vec X ⬝ᵥ (A ⊗ₖ B) *ᵥ vec X = (Xᵀ * B * X * A).trace := by
  simp only [kronecker_mulVec_vec, vec_dotProduct_vec, hA.eq, mul_assoc]

theorem trace_form_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix n n ℝ) :
    0 ≤ (Xᵀ * B * X * A).trace :=
  ((hA.kronecker hB).dotProduct_mulVec_nonneg (vec X)).trans_eq (vec_kronecker_vec hA.1)

theorem trace_form_pos (hA : A.PosDef) (hB : B.PosDef) (hX : X ≠ 0) : 0 < (Xᵀ * B * X * A).trace :=
  ((hA.kronecker hB).dotProduct_mulVec_pos (mt vec_eq_zero_iff.1 hX)).trans_eq
    (vec_kronecker_vec hA.1)

variable [DecidableEq n]

theorem trace_sq_le_of_abs_le {c : ℝ} (hY : Y.PosDef) (hX : X.IsSymm)
    (h : ∀ x, |x ⬝ᵥ X *ᵥ x| ≤ c * x ⬝ᵥ Y *ᵥ x) :
    (Y⁻¹ * X * (Y⁻¹ * X)).trace ≤ Fintype.card n * c ^ 2 := by
  have symm : (c • Y).IsSymm := IsSymm.smul hY.1 c
  have h₁ : (c • Y - X).PosSemidef := .of_dotProduct_mulVec_nonneg (symm.sub hX) fun x => by
    simpa [sub_mulVec, smul_mulVec] using (abs_le.1 (h x)).2
  have h₂ : (c • Y + X).PosSemidef := .of_dotProduct_mulVec_nonneg (symm.add hX) fun x => by
    simpa [add_mulVec, smul_mulVec, neg_le_iff_add_nonneg'] using (abs_le.1 (h x)).1
  have := trace_form_nonneg h₁ h₂ Y⁻¹
  rw [show Y⁻¹ᵀ = Y⁻¹ from hY.inv.1, mul_assoc (_ * _)] at this
  simp only [mul_add, mul_sub, add_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one,
    nonsing_inv_mul _ hY.det_pos.ne'.isUnit, trace_add, trace_sub, trace_smul, trace_one,
    smul_eq_mul] at this
  linarith

theorem trace_sq_nonneg {σ : ℝ} (hH : H.PosDef) (hX : Xᵀ * H = σ • (H * X)) :
    0 ≤ σ * (X * X).trace := by
  have := trace_form_nonneg hH.inv.posSemidef hH.posSemidef X
  rwa [hX, Matrix.smul_mul, Matrix.smul_mul, trace_smul, mul_assoc H, trace_conj hH.isUnit] at this

theorem trace_mul_sq_le {σ : ℝ} (hσ : σ ≠ 0) (hH : H.PosDef) (hX : Xᵀ * H = σ • (H * X))
    (hY : Yᵀ * H = σ • (H * Y)) : (X * Y).trace ^ 2 ≤ (X * X).trace * (Y * Y).trace := by
  have := discrim_le_zero (a := σ * (X * X).trace) (b := 2 * σ * (X * Y).trace)
    (c := σ * (Y * Y).trace) fun t => by
      have := trace_sq_nonneg (X := t • X + Y) (σ := σ) hH
        (by simp [add_mul, mul_add, hX, hY, smul_comm t σ])
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul,
        smul_eq_mul, trace_mul_comm Y X] at this
      linarith
  rw [discrim] at this
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < σ ^ 2)

theorem trace_projection_sq_le (hH : H.PosDef) (hP : Pᵀ * H = H * P) (idem : P * P = P)
    (hS : Sᵀ * H = H * S) : (P * S).trace ^ 2 ≤ Fintype.card n * (S * S).trace := by
  refine (trace_mul_sq_le one_ne_zero hH (by simpa) (by simpa)).trans
    (mul_le_mul_of_nonneg_right ?_ ?_)
  · have := trace_sq_nonneg (X := (1 : Matrix n n ℝ) - P) (σ := 1) hH (by simp [mul_sub, sub_mul, hP])
    simpa [Matrix.mul_sub, Matrix.sub_mul, idem] using this
  · simpa using trace_sq_nonneg (X := S) (σ := 1) hH (by simpa)

theorem trace_commutator_sq_le {c : ℝ} (hH : H.PosDef) (hP : Pᵀ * H = H * P) (idem : P * P = P)
    (hS : Sᵀ * H = H * S) (hJ : Jᵀ * H = -(H * J)) (hc : -c ≤ (J * J).trace) :
    (P * (J * S - S * J)).trace ^ 2 ≤ 2 * c * ((P * S - P * S * P) * S).trace := by
  have skew : (S * P - P * S)ᵀ * H = (-1 : ℝ) • (H * (S * P - P * S)) := by
    simp only [transpose_sub, transpose_mul, sub_mul, mul_assoc, hS, hP]
    simp [mul_sub, ← mul_assoc, hS, hP]
  have e₁ : ((S * P - P * S) * J).trace = (P * (J * S - S * J)).trace := by
    simp only [sub_mul, mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle P J S]
  have e₂ : ((S * P - P * S) * (S * P - P * S)).trace = -2 * ((P * S - P * S * P) * S).trace := by
    simp only [sub_mul, mul_sub, trace_sub, ← mul_assoc]
    rw [trace_mul_comm (S * P * S), trace_mul_comm (P * S * S), mul_assoc S P P, idem,
      ← trace_mul_cycle P S S]
    simp only [← mul_assoc, idem]
    ring
  have h₁ := trace_mul_sq_le (Y := J) (by simp) hH skew (by simpa)
  have h₂ := trace_sq_nonneg hH skew
  rw [e₁] at h₁
  rw [e₂] at h₁ h₂
  nlinarith

end MainClauses.AnabelianReciprocity.ProP.Index.Hodge
