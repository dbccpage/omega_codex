import MUBFullBridge.WitnessStages

/-! The task is to bound output length for every input to a corrected kernel
map. The cost is the Euclidean norm of the output at fixed input length.
All lower stretches below use the corresponding integer Gram test. -/

namespace MUBFullBridge.WitnessStages
open WitnessMatrixBounds MatrixEvidence CompactCover
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-- A Gram residual of operator norm at most `g` bounds the loss of squared length. -/
theorem gram_lower_stretch {m n : Nat} (A : Matrix (Fin m) (Fin n) ℂ)
    {g σ : ℝ} (hg : ‖Aᴴ*A-1‖ ≤ g) (hσ : 0 ≤ σ) (hσ2 : σ^2 ≤ 1-g)
    (x : Euc n) : σ * ‖x‖ ≤ ‖Matrix.toEuclideanLin A x‖ := by
  let B := (1 - Aᴴ*A).toEuclideanLin x
  have hB : B = x - A.toEuclideanLin.adjoint (A.toEuclideanLin x) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [B, Matrix.toEuclideanLin, map_sub, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  have hBx : ‖B‖ ≤ g*‖x‖ :=
    ((1-Aᴴ*A).l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right
      (by rwa [norm_sub_rev]) (norm_nonneg x))
  have hinner := (re_inner_le_norm (𝕜 := ℂ) x B).trans
    (mul_le_mul_of_nonneg_left hBx (norm_nonneg x))
  rw [hB, inner_sub_right, LinearMap.adjoint_inner_right, map_sub, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq] at hinner
  apply (sq_le_sq₀ (mul_nonneg hσ (norm_nonneg _)) (norm_nonneg _)).mp
  nlinarith only [hinner, mul_le_mul_of_nonneg_right hσ2 (sq_nonneg ‖x‖)]

/-- The squared integer floor in the deposited row supplies the stretch of the
corrected map at every input, after subtracting its measured perturbation. -/
theorem measured_lower_stretch {m n s gram correction stretch : Nat} {w : Grid m n}
    (hs : 0 < s) (hgram : gramCheck s gram w = true)
    (hfloor : (stretch+correction)^2 + gram*s ≤ s^2)
    (T : Euc n →ₗ[ℂ] Euc m)
    (hT : ∀ x, ‖T x - (eval s w).toEuclideanLin x‖ ≤ (correction:ℝ)/s * ‖x‖) (x : Euc n) :
    (stretch:ℝ)/s * ‖x‖ ≤ ‖T x‖ := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hf : ((stretch:ℝ) + correction)^2 + gram*s ≤ (s:ℝ)^2 := by exact_mod_cast hfloor
  have hσ : (((stretch:ℝ)+correction)/s)^2 ≤ 1-(gram:ℝ)/s := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs')]
    field_simp
    nlinarith only [hf]
  have result := QuaternionicBridge.lower_bound_after_kernel_correction
    (eval s w).toEuclideanLin T
    (gram_lower_stretch _ (gramCheck_sound hs hgram) (by positivity) hσ) hT x
  rwa [add_div, add_sub_cancel_right] at result

/-- A complete integer stage supplies surjectivity, an exact kernel map, its
error at every vector, and its positive lower stretch from the scalar row. -/
def SpanningStage {m n k : Nat} (actual : Matrix (Fin m) (Fin n) ℂ)
    (basis : Matrix (Fin n) (Fin k) ℂ) (err stretch : ℝ) : Prop :=
  0 < stretch ∧ Function.Surjective actual.toEuclideanLin ∧
    ∃ T : Euc k →ₗ[ℂ] Euc n,
      (∀ x, actual.toEuclideanLin (T x) = 0) ∧
      (∀ x, ‖T x - basis.toEuclideanLin x‖ ≤ err*‖x‖) ∧
      (∀ x, stretch*‖x‖ ≤ ‖T x‖)

theorem first_spanning_stage (p : Payload) (r : Row) (hv : r.valid = true)
    (h : firstCheck p r = true) (actual : Matrix (Fin 4) (Fin 12) ℂ)
    (ha : ‖actual - eval scale (table p.a0 4 12)‖ ≤ (p.bounds.deltaA:ℝ)/scale) :
    SpanningStage actual (eval scale (table p.w 12 8)) ((r.eW:ℝ)/scale) ((r.sW:ℝ)/scale) := by
  obtain ⟨hsur,T,hker,herr⟩ := firstCheck_sound p r h actual ha
  simp only [firstCheck, Bool.and_eq_true] at h
  simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hs, hf⟩ : 0 < r.sW ∧ (r.sW+r.eW)^2 + r.gW*scale ≤ scale^2 := by tauto
  exact ⟨div_pos (by exact_mod_cast hs) (by norm_num [scale] : 0 < (scale:ℝ)), hsur, T, hker, herr,
    measured_lower_stretch (by decide) h.1.1.1.1 hf T herr⟩

theorem second_spanning_stage (p : Payload) (r : Row) (hv : r.valid = true)
    (h : secondCheck p r = true) (actual : Matrix (Fin 16) (Fin 28) ℂ)
    (ha : ‖actual - eval scale (selectedTable p)‖ ≤ (r.dH:ℝ)/scale) :
    SpanningStage actual (eval scale (table p.v 28 12)) ((r.eV:ℝ)/scale) ((r.sV:ℝ)/scale) := by
  obtain ⟨hsur,T,hker,herr⟩ := secondCheck_sound p r h actual ha
  simp only [secondCheck, Bool.and_eq_true] at h
  simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hs, hf⟩ : 0 < r.sV ∧ (r.sV+r.eV)^2 + r.gV*scale ≤ scale^2 := by tauto
  exact ⟨div_pos (by exact_mod_cast hs) (by norm_num [scale] : 0 < (scale:ℝ)), hsur, T, hker, herr,
    measured_lower_stretch (by decide) h.1.1.1.1 hf T herr⟩

end MUBFullBridge.WitnessStages
