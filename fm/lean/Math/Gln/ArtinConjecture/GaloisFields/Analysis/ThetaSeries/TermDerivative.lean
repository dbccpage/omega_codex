import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.CauchyEstimate
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaSmoothness
open ArtinGalois.Z
variable {J : Type} [Fintype J] [DecidableEq J]

def term (α : Frac J) (l : J → ℂ) (H : J → J → ℂ) (A : J → J → J → ℂ) : ℂ :=
  α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l) * (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det

theorem theta_eq (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) : theta α H A = ∑' l, term α l H A := rfl

def R (l : J → ℂ) (A : J → J → J → ℂ) : Matrix J J ℂ := Matrix.of fun i => Matrix.of (A i) *ᵥ star l

def g (α : Frac J) (l : J → ℂ) (u : J → ℂ) : ℂ := α l u * cexp (-(l ⬝ᵥ u))

theorem term_eq (α : Frac J) (l : J → ℂ) (H : J → J → ℂ) (A : J → J → J → ℂ) :
    term α l H A = g α l (Matrix.of H *ᵥ star l) * (R l A).det := rfl

theorem R_smul (l : J → ℂ) (c : ℂ) (A : J → J → J → ℂ) : R l (c • A) = c • R l A := by
  ext i k; simp [R, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem theta_smul (α : Frac J) (H : J → J → ℂ) (c : ℂ) (A : J → J → J → ℂ) :
    theta α H (c • A) = c ^ Fintype.card J * theta α H A := by
  rw [theta_eq, theta_eq, ← tsum_mul_left]; congr 1; funext l
  rw [term_eq, term_eq, R_smul, det_smul]; ring

theorem dom_smul {H : J → J → ℂ} (hH : H ∈ Dom J) {r : ℝ} (hr : 0 < r) : r • H ∈ Dom J := by
  unfold Dom at *
  simp only [Set.mem_setOf_eq] at *
  have e : Matrix.of (r • H) + (Matrix.of (r • H))ᴴ = (r : ℂ) • (Matrix.of H + (Matrix.of H)ᴴ) := by
    ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]; ring
  rw [e]; exact hH.smul (by exact_mod_cast hr)

theorem herm_form (A : Matrix J J ℂ) (x : J → ℂ) :
    star x ⬝ᵥ ((A + Aᴴ) *ᵥ x) = ((2 * (star x ⬝ᵥ (A *ᵥ x)).re : ℝ) : ℂ) := by
  have h : star x ⬝ᵥ (Aᴴ *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec, conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Pi.star_apply, star_star]; ring
  rw [add_mulVec, dotProduct_add, h, Complex.star_def, Complex.add_conj]

theorem mem_dom_iff (H : J → J → ℂ) :
    H ∈ Dom J ↔ ∀ x : J → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (Matrix.of H *ᵥ x)).re := by
  unfold Dom
  simp only [Set.mem_setOf_eq, posDef_iff_dotProduct_mulVec, herm_form]
  constructor
  · rintro ⟨-, h⟩ x hx
    have := h hx
    rw [Complex.zero_lt_real] at this
    linarith
  · intro h
    refine ⟨isHermitian_add_transpose_self _, fun x hx => ?_⟩
    rw [Complex.zero_lt_real]
    linarith [h x hx]

theorem dom_open : IsOpen (Dom J) := by
  rw [isOpen_iff_mem_nhds]
  intro H0 hH0
  let q : (J → J → ℂ) × (J → ℂ) → ℝ := fun z => (star z.2 ⬝ᵥ (Matrix.of z.1 *ᵥ z.2)).re
  have hq : Continuous q := by
    simp only [q, dotProduct, mulVec, Matrix.of_apply]
    fun_prop
  have hev : ∀ᶠ H in 𝓝 H0, ∀ x ∈ Metric.sphere (0 : J → ℂ) 1, 0 < q (H, x) := by
    refine (isCompact_sphere (0 : J → ℂ) 1).eventually_forall_of_forall_eventually fun x hx => ?_
    have hx0 : x ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx; norm_num at hx
    exact hq.continuousAt.eventually (lt_mem_nhds ((mem_dom_iff H0).1 hH0 x hx0))
  filter_upwards [hev] with H hH
  rw [mem_dom_iff]
  intro x hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set a : ℝ := ‖x‖⁻¹ with ha
  have hap : 0 < a := inv_pos.2 hxn
  have h1 : ‖(a : ℂ) • x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hap, ha, inv_mul_cancel₀ hxn.ne']
  have h2 := hH _ (mem_sphere_zero_iff_norm.2 h1)
  have e : q (H, (a : ℂ) • x) = a ^ 2 * (star x ⬝ᵥ (Matrix.of H *ᵥ x)).re := by
    simp only [q, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  rw [e] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

theorem dom_ball {H0 : J → J → ℂ} (h : H0 ∈ Dom J) : ∃ ρ > 0, Metric.closedBall H0 ρ ⊆ Dom J := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 dom_open H0 h
  exact ⟨ε / 2, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hb⟩

theorem theta_bound (h1a : T1a) (h1b : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α) {C : Set (J → J → ℂ)}
    (hC : C ⊆ Dom J) (hCc : IsCompact C) (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ H ∈ C, ∀ Q : J → J → J → ℂ,
      ∀ r : ℝ, 0 < r → ‖theta α (r • H) Q‖ ≤
        K * (1 + ‖Q‖) ^ Fintype.card J * (if r ≤ 1 then r ^ N else (r ^ N)⁻¹) := by
  obtain ⟨c1, hc1⟩ := h1b J α hα C hC hCc N
  obtain ⟨c2, hc2⟩ := ((h1a J α hα).2 C hC hCc).2 N
  refine ⟨max (max c1 c2) 0, le_max_right _ _, fun H hH Q r hr => ?_⟩
  set s : ℝ := 1 + ‖Q‖ with hs
  have hs0 : 0 < s := by positivity
  set Q' := ((s⁻¹ : ℝ) : ℂ) • Q with hQ'
  have hQ'n : ‖Q'‖ ≤ 1 := by
    rw [hQ', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0)]
    rw [inv_mul_le_iff₀ hs0]; linarith
  have hQ : Q = (s : ℂ) • Q' := by
    rw [hQ', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0.ne', Complex.ofReal_one, one_smul]
  rw [hQ, theta_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hK1 : c1 ≤ max (max c1 c2) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : c2 ≤ max (max c1 c2) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hsp : 0 ≤ s ^ Fintype.card J := by positivity
  split_ifs with h
  · have := hc1 H hH Q' hQ'n r hr h
    calc s ^ Fintype.card J * ‖theta α (r • H) Q'‖ ≤ s ^ Fintype.card J * (c1 * r ^ N) := by gcongr
      _ ≤ s ^ Fintype.card J * (max (max c1 c2) 0 * r ^ N) := by gcongr
      _ = _ := by ring
  · have := hc2 H hH Q' hQ'n r (by linarith)
    calc s ^ Fintype.card J * ‖theta α (r • H) Q'‖ ≤ s ^ Fintype.card J * (c2 / r ^ N) := by gcongr
      _ ≤ s ^ Fintype.card J * (max (max c1 c2) 0 / r ^ N) := by gcongr
      _ = _ := by ring

theorem g_diff {α : Frac J} (hα : Good α) (l : J → ℂ) : Differentiable ℂ (g α l) := by
  obtain ⟨Λ, _, _, n, xs, P, hP⟩ := hα
  have e : (fun u => α l u) = fun u => ∑ i, if l - xs i ∈ Λ then
      MvPolynomial.eval (Sum.elim u (star l)) (P i) else 0 := funext (hP l)
  have h1 : Differentiable ℂ (fun u => α l u) := by
    rw [e]
    refine Differentiable.fun_sum fun i _ => ?_
    by_cases h : l - xs i ∈ Λ
    · simp only [h, if_true]; exact eval_diff _ _
    · simp only [h, if_false]; exact differentiable_const _
  have h2 : Differentiable ℂ (fun u : J → ℂ => cexp (-(l ⬝ᵥ u))) := by
    simp only [dotProduct]; fun_prop
  exact h1.mul h2

theorem entry_bound (l : J → ℂ) (Q : J → J → J → ℂ) (i k : J) :
    ‖R l Q i k‖ ≤ Fintype.card J * ‖Q‖ * ‖l‖ := by
  simp only [R, Matrix.of_apply, mulVec, dotProduct]
  calc ‖∑ m, Q i k m * star l m‖ ≤ ∑ m, ‖Q i k m * star l m‖ := norm_sum_le _ _
    _ ≤ ∑ _m : J, ‖Q‖ * ‖l‖ := Finset.sum_le_sum fun m _ => by
        rw [norm_mul, Pi.star_apply, norm_star]
        gcongr
        · exact (norm_le_pi_norm _ m).trans ((norm_le_pi_norm _ k).trans (norm_le_pi_norm _ i))
        · exact norm_le_pi_norm _ m
    _ = _ := by simp; ring

theorem det_R_bound (l : J → ℂ) (Q : J → J → J → ℂ) :
    ‖(R l Q).det‖ ≤ (Fintype.card J).factorial * (Fintype.card J * ‖Q‖) ^ Fintype.card J *
      (1 + ‖l‖) ^ Fintype.card J := by
  calc ‖(R l Q).det‖ ≤ (Fintype.card J).factorial * (Fintype.card J * ‖Q‖ * ‖l‖) ^ Fintype.card J :=
        det_norm_le _ (entry_bound l Q)
    _ ≤ (Fintype.card J).factorial * (Fintype.card J * ‖Q‖ * (1 + ‖l‖)) ^ Fintype.card J := by
        gcongr; linarith [norm_nonneg l]
    _ = _ := by rw [mul_pow]; ring

theorem term_bound {α : Frac J} {l : J → ℂ} {H : J → J → ℂ} {Q : J → J → J → ℂ} {b S : ℝ}
    (hb : ‖α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l)‖ * (1 + ‖l‖) ^ Fintype.card J ≤ b)
    (hQ : ‖Q‖ ≤ S) :
    ‖term α l H Q‖ ≤ (Fintype.card J).factorial * (Fintype.card J * S) ^ Fintype.card J * b := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hQ
  unfold term
  rw [norm_mul]
  have hd := det_R_bound l Q
  have hd' : ‖(R l Q).det‖ ≤ (Fintype.card J).factorial * (Fintype.card J * S) ^ Fintype.card J *
      (1 + ‖l‖) ^ Fintype.card J := hd.trans (by gcongr)
  calc _ ≤ ‖α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l)‖ *
        ((Fintype.card J).factorial * (Fintype.card J * S) ^ Fintype.card J * (1 + ‖l‖) ^ Fintype.card J) :=
        mul_le_mul_of_nonneg_left hd' (norm_nonneg _)
    _ = (Fintype.card J).factorial * (Fintype.card J * S) ^ Fintype.card J *
        (‖α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l)‖ * (1 + ‖l‖) ^ Fintype.card J) := by ring
    _ ≤ _ := by gcongr

def ThetaTermLineDerivative (α : Frac J) (l : J → ℂ) (j0 : J) (P0 P1 : J → J → ℂ) (Mt : J → J → J → ℂ) (x y : J → J → ℂ) : ℂ :=
  fderiv ℂ (g α l) (Matrix.of P0 *ᵥ star l) (Matrix.of P1 *ᵥ star l) *
      ((R l Mt).updateRow j0 (Matrix.of x *ᵥ star l)).det +
    g α l (Matrix.of P0 *ᵥ star l) * ((R l Mt).updateRow j0 (Matrix.of y *ᵥ star l)).det

theorem mulVec_line (P0 P1 : J → J → ℂ) (z : ℂ) (s : J → ℂ) :
    Matrix.of (P0 + z • P1) *ᵥ s = Matrix.of P0 *ᵥ s + z • (Matrix.of P1 *ᵥ s) := by
  ext k; simp [mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem R_update (l : J → ℂ) (Mt : J → J → J → ℂ) (j0 : J) (X : J → J → ℂ) :
    R l (Function.update Mt j0 X) = (R l Mt).updateRow j0 (Matrix.of X *ᵥ star l) := by
  ext i k
  by_cases h : i = j0
  · subst h; simp [R, updateRow_apply]
  · simp [R, updateRow_apply, h]

theorem term_line (α : Frac J) (l : J → ℂ) (j0 : J) (P0 P1 : J → J → ℂ) (Mt : J → J → J → ℂ)
    (x y : J → J → ℂ) (z : ℂ) :
    term α l (P0 + z • P1) (Function.update Mt j0 (x + z • y)) =
      g α l (Matrix.of P0 *ᵥ star l + z • (Matrix.of P1 *ᵥ star l)) *
        (((R l Mt).updateRow j0 (Matrix.of x *ᵥ star l)).det +
          z * ((R l Mt).updateRow j0 (Matrix.of y *ᵥ star l)).det) := by
  rw [term_eq, R_update, mulVec_line, mulVec_line, det_updateRow_add, det_updateRow_smul]

theorem line_deriv {α : Frac J} (hα : Good α) (l u0 u1 : J → ℂ) (d0 d1 : ℂ) :
    HasDerivAt (fun z : ℂ => g α l (u0 + z • u1) * (d0 + z * d1))
      (fderiv ℂ (g α l) u0 u1 * d0 + g α l u0 * d1) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => u0 + z • u1) u1 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u1).const_add u0
  have h2 : HasDerivAt (fun z : ℂ => g α l (u0 + z • u1)) (fderiv ℂ (g α l) u0 u1) 0 := by
    have := ((g_diff hα l) (u0 + (0 : ℂ) • u1)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
    rw [zero_smul, add_zero] at this
    exact this
  have h3 : HasDerivAt (fun z : ℂ => d0 + z * d1) d1 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const d1).const_add d0
  have h4 := h2.mul h3
  simp only [zero_mul, add_zero, zero_smul] at h4
  exact h4

theorem line_diff {α : Frac J} (hα : Good α) (l u0 u1 : J → ℂ) (d0 d1 : ℂ) :
    Differentiable ℂ (fun z : ℂ => g α l (u0 + z • u1) * (d0 + z * d1)) := by
  have : Differentiable ℂ (fun z : ℂ => u0 + z • u1) := by fun_prop
  exact ((g_diff hα l).comp this).mul (by fun_prop)

theorem tw (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J) {P0 : J → J → ℂ}
    (hP0 : P0 ∈ Dom J) (P1 : J → J → ℂ) (Mt : J → J → J → ℂ) (x y : J → J → ℂ) :
    HasSum (fun l => ThetaTermLineDerivative α l j0 P0 P1 Mt x y)
      (deriv (fun z : ℂ => theta α (P0 + z • P1) (Function.update Mt j0 (x + z • y))) 0) := by
  obtain ⟨ρ, hρ, hball⟩ := dom_ball hP0
  obtain ⟨b, hbs, hb⟩ := ((h1a J α hα).2 _ hball (isCompact_closedBall P0 ρ)).1
  set δ : ℝ := ρ / (‖P1‖ + 1) with hδ
  have hδp : 0 < δ := by positivity
  set S : ℝ := ‖Mt‖ + ‖x‖ + δ * ‖y‖ with hS
  have hP : ∀ z ∈ Metric.ball (0 : ℂ) δ, P0 + z • P1 ∈ Metric.closedBall P0 ρ := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖z‖ * ‖P1‖ ≤ δ * (‖P1‖ + 1) := by
          apply mul_le_mul hz.le (by linarith) (norm_nonneg _) hδp.le
      _ = ρ := by rw [hδ]; field_simp
  have hQ : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖Function.update Mt j0 (x + z • y)‖ ≤ S := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hS0 : 0 ≤ S := by positivity
    refine (pi_norm_le_iff_of_nonneg hS0).2 fun i => ?_
    by_cases h : i = j0
    · subst h
      rw [Function.update_self]
      calc ‖x + z • y‖ ≤ ‖x‖ + ‖z‖ * ‖y‖ := by rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖x‖ + δ * ‖y‖ := by gcongr
        _ ≤ S := by rw [hS]; linarith [norm_nonneg Mt]
    · rw [Function.update_of_ne h]
      calc ‖Mt i‖ ≤ ‖Mt‖ := norm_le_pi_norm _ i
        _ ≤ S := by rw [hS]; have := norm_nonneg x; have := norm_nonneg y; nlinarith [hδp.le]
  have hdiff : ∀ l, Differentiable ℂ (fun z : ℂ => term α l (P0 + z • P1) (Function.update Mt j0 (x + z • y))) := by
    intro l
    simp only [term_line]
    exact line_diff hα l _ _ _ _
  have key := hasSum_deriv_of_summable_norm
    (F := fun l z => term α l (P0 + z • P1) (Function.update Mt j0 (x + z • y)))
    (u := fun l => (Fintype.card J).factorial * (Fintype.card J * S) ^ Fintype.card J * b l)
    (hbs.mul_left _) (fun l => (hdiff l).differentiableOn) Metric.isOpen_ball
    (fun l z hz => term_bound (hb _ (hP z hz) l) (hQ z hz)) (Metric.mem_ball_self hδp)
  have e : ∀ l, deriv (fun z : ℂ => term α l (P0 + z • P1) (Function.update Mt j0 (x + z • y))) 0 =
      ThetaTermLineDerivative α l j0 P0 P1 Mt x y := by
    intro l
    have h := line_deriv hα l (Matrix.of P0 *ᵥ star l) (Matrix.of P1 *ᵥ star l)
      ((R l Mt).updateRow j0 (Matrix.of x *ᵥ star l)).det ((R l Mt).updateRow j0 (Matrix.of y *ᵥ star l)).det
    simp only [← term_line] at h
    exact h.deriv
  simp only [e] at key
  exact key

theorem term_summable (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) {P : J → J → ℂ}
    (hP : P ∈ Dom J) (Q : J → J → J → ℂ) : Summable (fun l => term α l P Q) := by
  obtain ⟨b, hbs, hb⟩ := ((h1a J α hα).2 {P} (Set.singleton_subset_iff.2 hP) isCompact_singleton).1
  exact Summable.of_norm_bounded (hbs.mul_left _) fun l => term_bound (hb P rfl l) le_rfl

end ArtinGaloisProofs.ThetaSmoothness
