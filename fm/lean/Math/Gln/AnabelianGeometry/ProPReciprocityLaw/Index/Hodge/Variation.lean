import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Calculus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Hodge
open Matrix Filter Topology
open Complex (I)
open scoped Kronecker

variable {n : Type} [Fintype n]

theorem posDef_blockDiagonal {o : Type} [Fintype o] [DecidableEq o] {H : o → Matrix n n ℝ}
    (h : ∀ j, (H j).PosDef) : (blockDiagonal H).PosDef := by
  refine .of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simp only [IsHermitian, blockDiagonal_conjTranspose, (h _).1.eq]
  obtain ⟨⟨i, j⟩, hj⟩ := Function.ne_iff.1 hx
  refine (Finset.sum_pos' (fun j _ => (h j).posSemidef.dotProduct_mulVec_nonneg fun i => x (i, j))
    ⟨j, Finset.mem_univ j, (h j).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hj⟩)⟩).trans_eq ?_
  simp [dotProduct, mulVec, Fintype.sum_prod_type_right, blockDiagonal_apply]

structure IsHodgeAt (c k : ℝ) (H J : ℂ → Matrix n n ℝ) (S : ℂ → ℂ → Matrix n n ℝ) (w : ℂ) :
    Prop where
  posDef : (H w).PosDef
  metric : ∀ v, HasMatDeriv H (H w * S v w) w v
  grading : ∀ v, HasMatDeriv J (S (I * v) w) w v
  skew : (J w)ᵀ * H w = -(H w * J w)
  bracket : ∀ v, J w * S v w - S v w * J w = (2 : ℝ) • S (I * v) w
  le_trace : -c ≤ (J w * J w).trace
  trace_le : ∀ v, (S v w * S v w).trace ≤ c * (k * ‖v‖) ^ 2

namespace IsHodgeAt
variable {c k : ℝ} {H J : ℂ → Matrix n n ℝ} {S : ℂ → ℂ → Matrix n n ℝ} {w : ℂ}

theorem mono (h : IsHodgeAt c k H J S w) {c' : ℝ} (hc : c ≤ c') : IsHodgeAt c' k H J S w :=
  { h with
    le_trace := (neg_le_neg hc).trans h.le_trace
    trace_le := fun v => (h.trace_le v).trans (by gcongr) }

theorem rotate_rotate (h : IsHodgeAt c k H J S w) (v : ℂ) : S (I * (I * v)) w = -S v w := by
  simpa [← mul_assoc] using congr(-$((h.grading (I * v)).neg_dir.unique (h.grading _)))

theorem trace_eq_zero (h : IsHodgeAt c k H J S w) (v : ℂ) : (S v w).trace = 0 := by
  simpa [h.rotate_rotate, trace_mul_comm (J w)] using congr(trace $(h.bracket (I * v)))

theorem selfAdjoint (h : ∀ᶠ y in 𝓝 w, IsHodgeAt c k H J S y) (v : ℂ) :
    (S v w)ᵀ * H w = H w * S v w := by
  have symm : (fun y => (H y)ᵀ) =ᶠ[𝓝 w] H := h.mono fun y hy => hy.posDef.1
  have := (h.self_of_nhds.metric v).transpose.unique ((h.self_of_nhds.metric v).congr symm)
  rwa [transpose_mul, symm.eq_of_nhds] at this

theorem harmonic (h : ∀ᶠ y in 𝓝 w, IsHodgeAt c k H J S y) (v : ℂ) :
    ∃ T, HasMatDeriv (S v) (-T) w v ∧ HasMatDeriv (S (I * v)) T w (I * v) := by
  obtain ⟨T, h₁, h₂⟩ := HasMatDeriv.exists_mixed (h.mono fun _ hy => hy.grading v)
    (h.mono fun _ hy => hy.grading (I * v))
  exact ⟨T, h₂.neg.congr (h.mono fun y hy => by simp [hy.rotate_rotate]), h₁⟩

theorem directSum {o : Type} [Fintype o] [DecidableEq o] {H J : o → ℂ → Matrix n n ℝ}
    {S : o → ℂ → ℂ → Matrix n n ℝ} (h : ∀ j, IsHodgeAt c k (H j) (J j) (S j) w) :
    IsHodgeAt (Fintype.card o * c) k (fun y => blockDiagonal (H · y))
      (fun y => blockDiagonal (J · y)) (fun v y => blockDiagonal (S · v y)) w where
  posDef := posDef_blockDiagonal fun j => (h j).posDef
  metric v := (HasMatDeriv.blockDiagonal fun j => (h j).metric v).congr_deriv (blockDiagonal_mul _ _)
  grading v := .blockDiagonal fun j => (h j).grading v
  skew := by
    simp only [blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_neg]
    exact congrArg _ (funext fun j => (h j).skew)
  bracket v := by
    simp only [← blockDiagonal_mul, ← blockDiagonal_sub, ← blockDiagonal_smul]
    exact congrArg _ (funext fun j => (h j).bracket v)
  le_trace := by
    rw [← blockDiagonal_mul, trace_blockDiagonal]
    exact (Finset.sum_le_sum fun j _ => (h j).le_trace).trans' (by simp)
  trace_le v := by
    rw [← blockDiagonal_mul, trace_blockDiagonal]
    exact (Finset.sum_le_sum fun j _ => (h j).trace_le v).trans (by simp [mul_assoc])

theorem tensorSquare [DecidableEq n] (h : IsHodgeAt c k H J S w) :
    IsHodgeAt (2 * Fintype.card n * c) k (fun y => H y ⊗ₖ H y)
      (fun y => J y ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix n n ℝ) ⊗ₖ J y)
      (fun v y => S v y ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix n n ℝ) ⊗ₖ S v y) w where
  posDef := h.posDef.kronecker h.posDef
  metric v := ((h.metric v).kronecker (h.metric v)).congr_deriv
    (by simp [mul_add, ← mul_kronecker_mul])
  grading v := (((h.grading v).kronecker (.const 1)).add
    ((HasMatDeriv.const 1).kronecker (h.grading v))).congr_deriv (by simp)
  skew := by
    simp only [transpose_add, ← kroneckerMap_transpose, add_mul, mul_add, ← mul_kronecker_mul, h.skew]
    ext
    simp [add_comm]
  bracket v := by
    simp only [add_mul, mul_add, ← mul_kronecker_mul, eq_add_of_sub_eq (h.bracket v), add_kronecker,
      kronecker_add, smul_kronecker, kronecker_smul, mul_one, one_mul]
    module
  le_trace := by
    simp only [add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, trace_add, trace_kronecker,
      trace_one]
    linarith [sq_nonneg (J w).trace,
      mul_le_mul_of_nonneg_left h.le_trace (Nat.cast_nonneg (Fintype.card n))]
  trace_le v := by
    simp only [add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, trace_add, trace_kronecker,
      trace_one, h.trace_eq_zero]
    linarith [mul_le_mul_of_nonneg_left (h.trace_le v) (Nat.cast_nonneg (Fintype.card n))]

end IsHodgeAt

end MainClauses.AnabelianReciprocity.ProP.Index.Hodge
