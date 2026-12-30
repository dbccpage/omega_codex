import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Form
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Trace
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Variation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Hodge
open Matrix Complex Filter Topology Metric Family ProP.Count Motives.Subvarieties
open scoped ComplexConjugate

theorem norm_deriv_le_im {f : ℂ → ℂ} {f' w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball w ρ)) (pos : ∀ y ∈ ball w ρ, 0 < (f y).im)
    (h : HasDerivAt f f' w) : ‖f'‖ ≤ 2 / ρ * (f w).im := by
  have hw := pos w (mem_ball_self hρ)
  have ne (y) (hy : y ∈ ball w ρ) : f y - conj (f w) ≠ 0 := fun e =>
    (add_pos (pos y hy) hw).ne' (by simpa using congr(im $e))
  have := norm_deriv_le_div_of_mapsTo_ball (R₂ := 1)
    ((hf.sub_const (f w)).fun_div (hf.sub_const (conj (f w))) ne) (fun y hy => by
      simp only [sub_self, zero_div, mem_closedBall_zero_iff, norm_div]
      refine div_le_one_of_le₀ (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
      simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
      linarith [mul_pos (pos y hy) hw]) hρ
  rw [((h.sub_const (f w)).fun_div (h.sub_const (conj (f w))) (ne w (mem_ball_self hρ))).deriv,
    sub_self, zero_mul, sub_zero, sq, mul_div_mul_right _ _ (ne w (mem_ball_self hρ)), sub_conj,
    norm_div, norm_mul, norm_I, norm_real, Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

variable {g : ℕ}

def shear (X : Mat g ℝ) (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) : Mat (g + g) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (-X) 1 * B * fromBlocks 1 0 X 1)

theorem shear_mul (X : Mat g ℝ) (B C) : shear X B * shear X C = shear X (B * C) := by
  have : fromBlocks (1 : Mat g ℝ) 0 X (1 : Mat g ℝ) * fromBlocks 1 0 (-X) (1 : Mat g ℝ) = 1 := by
    simp [fromBlocks_multiply]
  simp only [shear, reindex_apply, submatrix_mul_equiv, ← mul_assoc]
  rw [mul_assoc (_ * B), this, mul_one]

theorem trace_shear (X A B C D : Mat g ℝ) :
    (shear X (fromBlocks A B C D)).trace = A.trace + D.trace := by
  have block (A B C D : Mat g ℝ) :
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D)).trace = A.trace + D.trace :=
    (finSumFinEquiv.symm.sum_comp (fromBlocks A B C D).diag).trans (Fintype.sum_sum_type _)
  rw [shear, fromBlocks_multiply, fromBlocks_multiply, block]
  simp [trace_mul_comm X, add_assoc]

theorem complexStructure_eq_shear (Ω : Mat g ℂ) :
    complexStructure Ω = shear (Ω.map re) (fromBlocks 0 (Ω.map im)⁻¹ (-Ω.map im) 0) := by
  simp [complexStructure, shear, fromBlocks_multiply, sub_eq_add_neg]

def tangent (Ω V : Mat g ℂ) : Mat (g + g) ℝ :=
  letI Z := (Ω.map im)⁻¹
  shear (Ω.map re) (fromBlocks (Z * V.map re) (-(Z * V.map im * Z)) (-V.map im) (-(V.map re * Z)))

section algebra
variable {Ω : Mat g ℂ} (h : IsPeriodMatrix Ω) (V : Mat g ℂ)
include h

theorem tangent_I_smul : tangent Ω (I • V) = complexStructure Ω * tangent Ω V := by
  have hre : (I • V).map re = -V.map im := by ext; simp
  have him : (I • V).map im = V.map re := by ext; simp
  simp [tangent, complexStructure_eq_shear, shear_mul, fromBlocks_multiply, hre, him, ← mul_assoc,
    mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]

theorem conj_tangent : complexStructure Ω * tangent Ω V * complexStructure Ω = tangent Ω V := by
  let _ := h.2.isUnit.invertible
  simp [tangent, complexStructure_eq_shear, shear_mul, fromBlocks_multiply, mul_assoc]

theorem trace_tangent_sq_le {c : ℝ} (hV : V.IsSymm)
    (bound : ∀ x : Fin g → ℝ, ‖(ofReal ∘ x) ⬝ᵥ V *ᵥ (ofReal ∘ x)‖ ≤ c * x ⬝ᵥ Ω.map im *ᵥ x) :
    (tangent Ω V * tangent Ω V).trace ≤ 4 * g * c ^ 2 := by
  have h₁ := trace_sq_le_of_abs_le (c := c) h.2 (hV.map re) fun x => by
    simpa [dotProduct, mulVec] using (abs_re_le_norm _).trans (bound x)
  have h₂ := trace_sq_le_of_abs_le (c := c) h.2 (hV.map im) fun x => by
    simpa [dotProduct, mulVec] using (abs_im_le_norm _).trans (bound x)
  simp only [tangent, shear_mul, fromBlocks_multiply, trace_shear, neg_mul_neg, trace_add,
    trace_mul_comm (V.map re * _), trace_mul_comm (V.map im)]
  rw [← mul_assoc (V.map re * _), trace_mul_comm _ (Ω.map im)⁻¹]
  simp only [mul_assoc, Fintype.card_fin] at h₁ h₂ ⊢
  linarith

end algebra

def periodDeriv (Ω : ℂ → Mat g ℂ) (w : ℂ) : Mat g ℂ := of fun a b => deriv (Ω · a b) w

variable {Ω : ℂ → Mat g ℂ} {w : ℂ} {ρ : ℝ}

theorem hasMatDeriv_complexStructure (h : IsPeriodMatrix (Ω w))
    (hol : ∀ a b, AnalyticAt ℂ (Ω · a b) w) (v : ℂ) :
    HasMatDeriv (fun y => complexStructure (Ω y)) (tangent (Ω w) (v • periodDeriv Ω w)) w v := by
  have hX : HasMatDeriv (fun y => (Ω y).map re) ((v • periodDeriv Ω w).map re) w v :=
    fun a b => .of_analyticAt (hol a b) reCLM
  have hY : HasMatDeriv (fun y => (Ω y).map im) ((v • periodDeriv Ω w).map im) w v :=
    fun a b => .of_analyticAt (hol a b) imCLM
  have hZ := hY.inv h.2.det_pos.ne'
  refine HasMatDeriv.reindex (((hZ.mul hX).fromBlocks hZ (hY.neg.sub ((hX.mul hZ).mul hX))
    (hX.mul hZ).neg).congr_deriv ?_) _ _
  simp only [fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

variable (hρ : 0 < ρ) (h : ∀ y ∈ ball w ρ, IsPeriodMatrix (Ω y))
  (hol : ∀ a b, DifferentiableOn ℂ (Ω · a b) (ball w ρ))
include hρ h hol

theorem norm_periodDeriv_le (x : Fin g → ℝ) :
    ‖(ofReal ∘ x) ⬝ᵥ periodDeriv Ω w *ᵥ (ofReal ∘ x)‖ ≤ 2 / ρ * x ⬝ᵥ (Ω w).map im *ᵥ x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [dotProduct]
  have him (y) : x ⬝ᵥ (Ω y).map im *ᵥ x = ((ofReal ∘ x) ⬝ᵥ Ω y *ᵥ (ofReal ∘ x)).im := by
    simp [dotProduct, mulVec]
  have d (y) (hy : y ∈ ball w ρ) : HasDerivAt (fun y => (ofReal ∘ x) ⬝ᵥ Ω y *ᵥ (ofReal ∘ x))
      ((ofReal ∘ x) ⬝ᵥ periodDeriv Ω y *ᵥ (ofReal ∘ x)) y := by
    simp only [dotProduct, mulVec, periodDeriv, of_apply]
    exact .fun_sum fun a _ => .const_mul _ <| .fun_sum fun b _ =>
      ((hol a b).hasDerivAt (isOpen_ball.mem_nhds hy)).mul_const _
  rw [him]
  exact norm_deriv_le_im hρ (fun y hy => (d y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => ((h y hy).2.dotProduct_mulVec_pos hx).trans_eq (him y)) (d w (mem_ball_self hρ))

theorem isHodgeAt_hodgeForm :
    IsHodgeAt (2 * g) (3 / ρ) (fun y => hodgeForm (Ω y)) (fun y => complexStructure (Ω y))
      (fun v y => -(complexStructure (Ω y) * tangent (Ω y) (v • periodDeriv Ω y))) w := by
  have near : ∀ᶠ y in 𝓝 w, IsPeriodMatrix (Ω y) := eventually_of_mem (ball_mem_nhds w hρ) h
  have hw := near.self_of_nhds
  have dJ := hasMatDeriv_complexStructure hw fun a b => (hol a b).analyticAt (ball_mem_nhds w hρ)
  refine ⟨posDef_hodgeForm hw, fun v => ?_, fun v => ?_, ?_, fun v => ?_, ?_, fun v => ?_⟩
  · exact (((HasMatDeriv.const _).mul (dJ v)).congr (near.mono fun _ => hodgeForm_eq)).congr_deriv
      (by simp [← mul_assoc, hodgeForm_mul_complexStructure hw])
  · simpa [mul_smul, tangent_I_smul hw, ← mul_assoc, complexStructure_mul_self hw] using dJ v
  · rw [hodgeForm_mul_complexStructure hw, ← riemannForm_transpose,
      ← hodgeForm_mul_complexStructure hw, transpose_mul]
    exact congrArg _ (posDef_hodgeForm hw).1.symm
  · simp [mul_smul, tangent_I_smul hw, ← mul_assoc, complexStructure_mul_self hw, conj_tangent hw,
      two_smul]
  · simp [complexStructure_mul_self hw, two_mul]
  have symm : (periodDeriv Ω w).IsSymm := .ext fun a b =>
    EventuallyEq.deriv_eq (near.mono fun y hy => hy.1.apply a b)
  rw [neg_mul_neg, ← mul_assoc, conj_tangent hw]
  refine (trace_tangent_sq_le hw _ (c := ‖v‖ * (2 / ρ)) (symm.smul v) fun x => ?_).trans ?_
  · rw [smul_mulVec, dotProduct_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_periodDeriv_le hρ h hol x) (norm_nonneg v)
  · linear_combination 2 * (by positivity : 0 ≤ (g : ℝ) * (‖v‖ / ρ) ^ 2)

end MainClauses.AnabelianReciprocity.ProP.Index.Hodge
