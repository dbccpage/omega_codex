import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Ample.Levi
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Branches

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {d : Type} [Fintype d]

def realForm (H : Matrix d d ℂ) (x y : d → ℂ) : ℝ := (star x ⬝ᵥ H *ᵥ y).re

section forms
variable {G H : Matrix d d ℂ} {x y : d → ℂ}

theorem realForm_add : realForm (G + H) x y = realForm G x y + realForm H x y := by
  simp [realForm, add_mulVec]

theorem realForm_smul (a : ℝ) : realForm (a • H) x y = a * realForm H x y := by
  simp [realForm, smul_mulVec]

theorem realForm_mulVec_left : realForm H (G *ᵥ x) y = realForm (Gᴴ * H) x y := by
  simp [realForm, star_mulVec, ← dotProduct_mulVec]

theorem realForm_mulVec_right : realForm H x (G *ᵥ y) = realForm (H * G) x y := by
  simp [realForm]

theorem realForm_nonneg (h : H.PosSemidef) (x : d → ℂ) : 0 ≤ realForm H x x := h.re_dotProduct_nonneg x

theorem realForm_pos (h : H.PosDef) (hx : x ≠ 0) : 0 < realForm H x x := h.re_dotProduct_pos hx

theorem posDef_of_realForm (h : H.PosSemidef) (h₀ : ∀ x, realForm H x x = 0 → x = 0) : H.PosDef :=
  .of_dotProduct_mulVec_pos h.1 fun x hx => (h.dotProduct_mulVec_nonneg x).lt_of_ne' fun e =>
    hx (h₀ x (congrArg Complex.re e))

variable [DecidableEq d]

theorem realForm_diagonal (μ : d → ℝ) :
    realForm (diagonal fun i => (μ i : ℂ)) x x = ∑ i, μ i * ‖x i‖ ^ 2 := by
  simp only [realForm, dotProduct, mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem realForm_one : realForm 1 x x = ∑ i, ‖x i‖ ^ 2 := by
  simpa using realForm_diagonal (x := x) fun _ => 1

theorem exists_conj_eq_one (h : G.PosDef) : ∃ R : Matrix d d ℂ, Rᴴ * G * R = 1 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 h.inv.posSemidef.nonneg
  refine ⟨R, mul_eq_one_comm.1 ?_⟩
  rw [← mul_assoc, ← star_eq_conjTranspose, ← hR, nonsing_inv_mul _ h.det_pos.ne'.isUnit]

theorem det_le_det (hG : G.PosDef) (hH : H.IsHermitian) (h : ∀ x, realForm G x x ≤ realForm H x x) :
    ‖G.det‖ ≤ ‖H.det‖ ∧ ∀ v, ‖G.det‖ * realForm H v v ≤ ‖H.det‖ * realForm G v v := by
  obtain ⟨R, μ, e₁, e₂⟩ : ∃ (R : Matrix d d ℂ) (μ : d → ℝ), Rᴴ * G * R = 1 ∧
      Rᴴ * H * R = diagonal fun i => (μ i : ℂ) := by
    obtain ⟨R, hR⟩ := exists_conj_eq_one hG
    have hK := isHermitian_conjTranspose_mul_mul R hH
    have e (A U : Matrix d d ℂ) : (R * U)ᴴ * A * (R * U) = star U * (Rᴴ * A * R) * U := by
      simp [mul_assoc, star_eq_conjTranspose]
    refine ⟨R * hK.eigenvectorUnitary.1, hK.eigenvalues, ?_, ?_⟩
    · rw [e, hR]; simp
    · rw [e]; simpa [Function.comp_def] using hK.conjStarAlgAut_star_eigenvectorUnitary
  have f₁ (x) : realForm G (R *ᵥ x) (R *ᵥ x) = ∑ i, ‖x i‖ ^ 2 := by
    rw [realForm_mulVec_left, realForm_mulVec_right, e₁, realForm_one]
  have f₂ (x) : realForm H (R *ᵥ x) (R *ᵥ x) = ∑ i, μ i * ‖x i‖ ^ 2 := by
    rw [realForm_mulVec_left, realForm_mulVec_right, e₂, realForm_diagonal]
  have hμ (i) : 1 ≤ μ i := by
    have := h (R *ᵥ Pi.single i 1)
    rw [f₁, f₂] at this
    simpa [Pi.single_apply, apply_ite norm] using this
  have hp (s : Finset d) : 1 ≤ ∏ i ∈ s, μ i :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => hμ i
  have hd : ‖H.det‖ = ‖G.det‖ * ∏ i, μ i := by
    have d₁ := congrArg det e₁
    have d₂ := congrArg det e₂
    simp only [det_mul, det_one, det_diagonal, ← Complex.ofReal_prod] at d₁ d₂
    rw [show H.det = G.det * (∏ i, μ i : ℝ) by linear_combination G.det * d₂ - H.det * d₁, norm_mul,
      Complex.norm_of_nonneg (zero_le_one.trans (hp _))]
  refine ⟨hd ▸ le_mul_of_one_le_right (norm_nonneg _) (hp _), fun v => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, R *ᵥ x = v :=
    ⟨(Rᴴ * G) *ᵥ v, by rw [mulVec_mulVec, mul_eq_one_comm.1 e₁, one_mulVec]⟩
  rw [f₁, f₂, hd, mul_assoc, Finset.mul_sum _ _ (∏ i, μ i)]
  gcongr with i hi
  rw [← Finset.mul_prod_erase _ _ hi]
  exact le_mul_of_one_le_right (zero_le_one.trans (hμ i)) (hp _)

theorem det_le_pow_mul_det (hG : G.PosSemidef) (hH : H.IsHermitian) {c : ℝ}
    (h : ∀ x, realForm G x x ≤ c * realForm H x x) : ‖G.det‖ ≤ |c| ^ Fintype.card d * ‖H.det‖ := by
  by_cases h₀ : G.det = 0
  · rw [h₀, norm_zero]; positivity
  have := (det_le_det (H := c • H) (hG.posDef_iff_det_ne_zero.2 h₀) (by simp [IsHermitian, hH.eq])
    (by simpa only [realForm_smul] using h)).1
  simpa using this

end forms

def IsNegative (H : ℂ → Matrix d d ℂ) (v : d → ℂ) (κ : ℝ) : Prop :=
  ∃ (Q : ℂ → Matrix d d ℂ) (r : ℂ → ℝ), AnalyticAt ℂ Q 0 ∧ Q 0 = H 0 ∧ ContinuousAt r 0 ∧ κ ≤ r 0 ∧
    ∀ᶠ s in 𝓝 0, ∀ y, (∀ x, 2 * realForm (Q s) y x ≤ realForm (H s) x x + realForm (H 0) y y) ∧
      2 * realForm (Q s) y v + ‖s‖ ^ 2 * r s ≤ realForm (H s) v v + realForm (H 0) y y

namespace IsNegative
variable {H H' : ℂ → Matrix d d ℂ} {v : d → ℂ} {κ κ' : ℝ}

theorem congr (h : IsNegative H v κ) (e : H =ᶠ[𝓝 0] H') : IsNegative H' v κ := by
  obtain ⟨Q, r, hQ, h₀, hr, hκ, h⟩ := h
  refine ⟨Q, r, hQ, h₀.trans e.self_of_nhds, hr, hκ, ?_⟩
  filter_upwards [h, e] with s h e'
  rwa [← e', ← e.self_of_nhds]

theorem add (h : IsNegative H v κ) (h' : IsNegative H' v κ') :
    IsNegative (fun s => H s + H' s) v (κ + κ') := by
  obtain ⟨Q, r, hQ, h₀, hr, hκ, h⟩ := h
  obtain ⟨Q', r', hQ', h₀', hr', hκ', h'⟩ := h'
  refine ⟨Q + Q', r + r', hQ.add hQ', by simp [h₀, h₀'], hr.add hr', add_le_add hκ hκ', ?_⟩
  filter_upwards [h, h'] with s h h' y
  simp only [Pi.add_apply, realForm_add]
  exact ⟨fun x => by linarith [(h y).1 x, (h' y).1 x], by linarith [(h y).2, (h' y).2]⟩

theorem smul (h : IsNegative H v κ) {a : ℝ} (ha : 0 ≤ a) : IsNegative (fun s => a • H s) v (a * κ) := by
  obtain ⟨Q, r, hQ, h₀, hr, hκ, h⟩ := h
  refine ⟨a • Q, a • r, hQ.const_smul, by simp [h₀], hr.const_smul a,
    mul_le_mul_of_nonneg_left hκ ha, h.mono fun s h y => ?_⟩
  simp only [Pi.smul_apply, realForm_smul, smul_eq_mul]
  exact ⟨fun x => by linarith [mul_le_mul_of_nonneg_left ((h y).1 x) ha],
    by linarith [mul_le_mul_of_nonneg_left (h y).2 ha]⟩

theorem leviAtLeast_log_det [DecidableEq d] (h : IsNegative H v κ) (hv : v ≠ 0) (hc : ContinuousAt H 0)
    (hp : ∀ᶠ s in 𝓝 0, (H s).PosDef) :
    LeviAtLeast (fun s => Real.log ‖(H s).det‖) (κ / realForm (H 0) v v) := by
  obtain ⟨Q, r, hQ, h₀, hr, hκ, h⟩ := h
  have p₀ := hp.self_of_nhds
  have d₀ := p₀.det_pos.ne'
  have hd := Hecke.analyticAt_det hQ
  have hf : Continuous fun A : Matrix d d ℂ => realForm A v v := by unfold realForm; fun_prop
  refine ⟨fun s => Real.log ‖(Q s).det ^ 2 / (H 0).det‖, fun s => r s / realForm (H s) v v,
    (hd.fun_pow 2).div_const.harmonicAt_log_norm (by simpa [h₀]), by simp [h₀, sq],
    hr.div (hf.continuousAt.comp hc) (realForm_pos p₀ hv).ne',
    div_le_div_of_nonneg_right hκ (realForm_pos p₀ hv).le, ?_⟩
  filter_upwards [h, hp, hd.continuousAt.eventually_ne (y := 0) (by rwa [h₀])] with s h hp hs
  set G := (Q s)ᴴ * (H 0)⁻¹ * Q s with hG
  have pG : G.PosDef :=
    (IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).2 hs.isUnit)).2 p₀.inv
  replace h (x) := h (((H 0)⁻¹ * Q s) *ᵥ x)
  simp only [realForm_mulVec_right, mul_nonsing_inv_cancel_left _ _ d₀.isUnit] at h
  simp only [realForm_mulVec_left, conjTranspose_mul, p₀.inv.1.eq, ← hG] at h
  have key := (det_le_det pG hp.1 fun x => by linarith [(h x).1 x]).2 v
  have g₀ := norm_pos_iff.2 pG.det_pos.ne'
  have g₁ := norm_pos_iff.2 hp.det_pos.ne'
  have g₂ := realForm_pos hp hv
  have e : ‖(Q s).det ^ 2 / (H 0).det‖ = ‖G.det‖ := by simp [hG]; ring
  have h₁ := Real.log_le_sub_one_of_pos (div_pos g₀ g₁)
  have h₂ : ‖G.det‖ / ‖(H s).det‖ ≤ realForm G v v / realForm (H s) v v := by
    rw [div_le_div_iff₀ g₁ g₂]; linarith
  have h₃ : (realForm G v v + ‖s‖ ^ 2 * r s) / realForm (H s) v v ≤ 1 :=
    (div_le_one g₂).2 (by linarith [(h v).2])
  rw [Real.log_div g₀.ne' g₁.ne'] at h₁
  rw [add_div, mul_div_assoc] at h₃
  rw [e]
  linarith

end IsNegative
end MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
