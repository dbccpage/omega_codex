import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.CellError

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open MeasureTheory Set Filter Topology Real

variable {n M : ℕ} {p : Vec n} {φ β β' : Vec n → ℝ} {R : ℝ} {x : Point n} {c d : ℂ}

def cellMap (M : ℕ) (x : Point n) : Atom n →+ Vec n := M • (Matrix.of x.1).mulVecLin.toAddMonoidHom.comp atomHom

def cellForm (M : ℕ) (x : Point n) (τ : ℝ) : Atom n →+ ℂ := .mk' (fun s => exp (-τ) • M • x.2.2 ⬝ᵥ atomHom s) fun _ _ => by
  simp only [map_add, dotProduct_add]

theorem cellBall_eq (M t) (φ : Vec n → ℝ) (c x τ) : cellBall M t (fun v => φ (v + c)) x τ =
    ballSum φ (cellMap M x) (cellForm M x τ) (address x t + c) (exp (-τ) • alphaAt x t) (exp τ • x.2.1) := by
  refine tsum_congr fun s => ?_
  rw [atomTerm, blur_shift, add_right_comm]
  congr 2
  · simp only [cellForm, AddMonoidHom.mk'_apply, smul_dotProduct, ← smul_add, norm_smul, Real.norm_eq_abs, abs_exp, mul_pow, ← exp_nat_mul, alphaAt, atomVec_cell,
      dotProduct_add, dotProduct_smul, atomHom_apply]
    push_cast; ring_nf
  · simp only [address, atomVec_cell, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl

theorem cellBall_zero (M) (φ : Vec n → ℝ) (x τ) : cellBall M 0 φ x τ = ballSum φ (cellMap M x) (cellForm M x τ) 0 0 (exp τ • x.2.1) := by
  simpa [alphaAt] using cellBall_eq M 0 φ 0 x τ

def move (U : Vec n ≃ₗ[ℂ] Vec n) (x : Point n) : Point n := (Matrix.of.symm (LinearMap.toMatrix' U.toLinearMap * Matrix.of x.1), U x.2.1, x.2.2)

theorem mulVec_move (U : Vec n ≃ₗ[ℂ] Vec n) (x : Point n) (v) : (Matrix.of (move U x).1).mulVec v = U ((Matrix.of x.1).mulVec v) := by
  simp [move, ← Matrix.mulVec_mulVec]

@[simp] theorem address_move (U : Vec n ≃ₗ[ℂ] Vec n) (x t) : address (move U x) t = U (address x t) := mulVec_move _ _ _

theorem cellBall_move (U : Vec n ≃ₗ[ℂ] Vec n) (M t φ x) : cellBall M t φ (move U x) = cellBall M t (fun v => φ (U v)) x := by
  ext τ; simp only [cellBall, atomTerm, blur_comp, address_move, ← Complex.coe_smul, map_smul]; rfl

theorem cellIntegrand_move (U : Vec n ≃ₗ[ℂ] Vec n) (M t φ x) : cellIntegrand M t φ (move U x) = cellIntegrand M t (fun v => φ (U v)) x := by
  ext τ; simp only [cellIntegrand, cellBall_move, map_zero]

theorem cellGreen_move (U : Vec n ≃ₗ[ℂ] Vec n) (M t φ x) : cellGreen M t φ (move U x) = cellGreen M t (fun v => φ (U v)) x := by
  simp only [cellGreen, cellIntegrand_move]

theorem integral_comp_zero (U : Vec n ≃ₗ[ℂ] Vec n) (h : ∫ v, φ v = 0) : ∫ v, φ (U v) = 0 := by
  let e := U.restrictScalars ℝ
  refine (e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.integral_map φ).symm.trans ?_
  refine (congrArg (fun μ => ∫ v, φ v ∂μ) (Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.isUnit_det'.ne_zero)).trans ?_
  simp [h]

theorem _root_.FormsAsCovers.Infinity.Tame.move (h : Tame x) (U : Vec n ≃ₗ[ℂ] Vec n) : Tame (move U x) :=
  ⟨U.map_ne_zero_iff.2 h.p_ne, h.alpha_ne, fun M m t φ b z => cellIntegrand_move U M t φ x ▸
    h.integrable M m t _ (b.comp (U.restrictScalars ℝ).toContinuousLinearEquiv) (integral_comp_zero U z)⟩

theorem left_ne (h : ‖c * d‖ = 1) : c ≠ 0 := by rintro rfl; simp at h

theorem right_ne (h : ‖c * d‖ = 1) : d ≠ 0 := by rintro rfl; simp at h

@[simp] theorem alphaAt_rescale (c d) (x : Point n) (t) : alphaAt (rescale c d x) t = d * alphaAt x t := smul_dotProduct _ _ _

theorem cellBall_rescale (h : ‖c * d‖ = 1) (M t φ) (x : Point n) (τ) : cellBall M t φ (rescale c d x) τ = cellBall M t φ x (τ + log ‖c‖) := by
  refine tsum_congr fun s => ?_
  rw [atomTerm, atomTerm, ← blur_exp_smul _ _ _ (left_ne h), alphaAt_rescale, norm_mul, mul_pow, mul_add, exp_add, mul_assoc (exp _)]
  rw [show address (rescale c d x) = address x from rfl]
  congr 5
  rw [neg_mul, ← mul_neg, ← log_inv, inv_eq_of_mul_eq_one_right (norm_mul c d ▸ h), two_mul, exp_add, exp_log (norm_pos_iff.2 (right_ne h)), sq]

open Classical in
def centre (M : ℕ) (t : Atom n) (φ : Vec n → ℝ) : ℝ := if ∃ s : Atom n, t + M • s = 0 then φ 0 else 0

theorem cell_rescale (h : ‖c * d‖ = 1) {t} (i : Integrable (cellIntegrand M t φ x)) : Integrable (cellIntegrand M t φ (rescale c d x)) ∧
    cellGreen M t φ (rescale c d x) = cellGreen M t φ x - centre M t φ * log ‖c‖ := by
  have e (x) : cellIntegrand M t φ x = fun τ => cellBall M t φ x τ - if τ ≤ 0 then centre M t φ else 0 := by
    ext τ; unfold cellIntegrand centre; split_ifs <;> tauto
  simp only [cellGreen, e, cellBall_rescale h] at i ⊢
  exact integral_shift i _

theorem _root_.FormsAsCovers.Infinity.Tame.rescale (k : Tame x) (h : ‖c * d‖ = 1) : Tame (rescale c d x) :=
  ⟨smul_ne_zero (left_ne h) k.p_ne, fun t e => by simp [right_ne h, k.alpha_ne t e], fun M m t φ b z => (cell_rescale h (k.integrable M m t φ b z)).1⟩

theorem eventually_abs_le_norm_sq_mul (hp : p ≠ 0) (h : Regular p (order n + 1) φ) : ∃ β, Reg p β ∧ Positive β ∧ 0 < β 0 ∧ ∀ R > 0, ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ t c x, Tame x → BoundedLabel R x →
    |late M p t (fun v => φ (v + c)) x| ≤ ‖x.2.1 - p‖ ^ 2 * (late M p 0 β x + ε) := by
  obtain ⟨β, r, pos, z, S, s, C, c0, b⟩ := exists_penalty hp h
  refine ⟨β, r, pos, z, fun R hR ε hε => ?_⟩
  have lim : Tendsto (fun M : ℕ => C * exp (-log M) * ∫ τ : ℝ, exp (-|τ| / 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C).mul_const (∫ τ : ℝ, exp (-|τ| / 1))
  filter_upwards [lim.eventually_le_const hε, eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (S * R)] with M small m1 m2 t c x hx bx
  have i1 := (integrable_exp_abs one_pos).const_mul (C * exp (-log M))
  have i2 := integrableOn_cellBall_largeTimes r hx m1 0
  refine (norm_integral_le_of_norm_le (f := cellBall M t (fun v => φ (v + c)) x) ((i2.add i1.integrableOn).const_mul (‖x.2.1 - p‖ ^ 2))
    (ae_restrict_of_forall_mem measurableSet_largeTimes fun τ j => ?_)).trans ?_
  · rw [Pi.add_apply, cellBall_eq, cellBall_zero, mul_add]
    refine (b _ (fun s => ?_) _ _ _ _ _ (exp_pos τ)).trans (add_le_add le_rfl ?_)
    · change _ ≤ ‖M • (Matrix.of x.1).mulVec (atomVec s)‖
      rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul]; grw [← m2, mul_assoc, ← bx.2]
    have t0 := pos_of_mem_largeTimes m1 j
    grw [← j.2.le]
    rw [mul_assoc, mul_left_comm]; gcongr
    simp only [← exp_nat_mul, ← exp_neg, ← exp_add, exp_le_exp, abs_of_pos t0, order]
    push_cast; nlinarith [j.1, (latticePower n).cast_nonneg (α := ℝ)]
  · rw [integral_const_mul, integral_add' i2 i1.integrableOn, late]; gcongr
    exact (setIntegral_le_integral i1 (.of_forall fun _ => by positivity)).trans (by rwa [integral_const_mul])

theorem Positive.late (h : Positive β) (M p x) : 0 ≤ late M p 0 β x := integral_nonneg fun τ => cellBall_zero M β x τ ▸ h _ _ _

end FormsAsCovers.Infinity.Unit
