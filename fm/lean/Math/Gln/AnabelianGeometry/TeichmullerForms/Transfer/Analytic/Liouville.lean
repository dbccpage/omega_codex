import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.MeanValue

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory Polynomial Bornology Asymptotics
open scoped ENNReal

namespace Liouville
variable {d N : ℕ}

theorem exists_polynomial {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : Tendsto (fun z => f z / z ^ N) (cobounded ℂ) (𝓝 0)) : ∃ Q : ℂ[X], Q.degree < N ∧ ∀ z, f z = Q.eval z := by
  simp only [degree_lt_iff_coeff_zero]
  induction N generalizing f with
  | zero => exact ⟨0, by simp, fun z => hf.apply_eq_of_tendsto_cocompact z (by simpa [cobounded_eq_cocompact] using h)⟩
  | succ N ih =>
    obtain ⟨Q, hQ, he⟩ := ih (f := dslope f 0)
      (differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)) (by
        have := h.sub ((tendsto_inv₀_cobounded.pow (N + 1)).const_mul (f 0))
        rw [zero_pow N.succ_ne_zero, mul_zero, sub_zero] at this
        refine this.congr' ((eventually_ne_cobounded 0).mono fun z hz => ?_)
        simp only [dslope_of_ne _ hz, slope_def_field, sub_zero]
        ring)
    refine ⟨C (f 0) + X * Q, ?_, fun z => ?_⟩
    · rintro (_ | m) hm
      · omega
      · simpa using hQ m (by omega)
    · have := sub_smul_dslope f 0 z
      simp_all

theorem exists_coefficients {g : (Fin d → ℂ) → ℂ}
    (h : ∀ x i, ∃ Q : ℂ[X], Q.degree < N ∧ ∀ z, g (Function.update x i z) = Q.eval z) :
    ∃ c : (Fin d → Fin N) → ℂ, ∀ x, g x = ∑ k, c k * ∏ i, x i ^ (k i : ℕ) := by
  induction d with
  | zero => exact ⟨fun _ => g 0, fun x => by simp [Subsingleton.elim x 0]⟩
  | succ d ih =>
    choose c hc using fun z : ℂ => ih (g := fun x => g (Fin.cons z x)) fun x i => by
      simpa only [Fin.cons_update] using h (Fin.cons z x) i.succ
    let L := Lagrange.basis (Finset.range N) (Nat.cast : ℕ → ℂ)
    refine ⟨fun k => ∑ m ∈ Finset.range N, c m (Fin.tail k) * (L m).coeff (k 0), fun x => ?_⟩
    obtain ⟨Q, hQ, he⟩ := h (Fin.cons 0 (Fin.tail x)) 0
    simp only [Fin.update_cons_zero] at he
    have hj (j : ℕ) : Q.coeff j = ∑ m ∈ Finset.range N, Q.eval (m : ℂ) * (L m).coeff j := by
      simpa using congr(coeff $(Lagrange.eq_interpolate (f := Q) (s := Finset.range N) Nat.cast_injective.injOn
        (by simpa)) j)
    have : g x = ∑ j : Fin N, Q.coeff j * x 0 ^ (j : ℕ) := by
      rw [sum_fin (fun j a => a * x 0 ^ j) (by simp) hQ, ← eval_eq_sum, ← he, Fin.cons_self_tail]
    rw [this, ← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hj, ← he, hc, Finset.sum_mul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_)
    simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.tail]
    ring

theorem exists_norm_eval_le (Q : MvPolynomial (Fin d) ℂ) :
    ∃ (c : NNReal) (n : ℕ), ∀ x, ‖MvPolynomial.eval x Q‖ ≤ c * (3 + ‖x‖) ^ n := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖₊, 0, by simp⟩
  | add Q Q' h h' =>
    obtain ⟨c, n, h⟩ := h
    obtain ⟨c', n', h'⟩ := h'
    refine ⟨c + c', n + n', fun x => ?_⟩
    have : 1 ≤ 3 + ‖x‖ := by linarith [norm_nonneg x]
    grw [map_add, norm_add_le, h, h', NNReal.coe_add, add_mul]
    gcongr <;> omega
  | mul_X Q i h =>
    obtain ⟨c, n, h⟩ := h
    refine ⟨c, n + 1, fun x => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, pow_succ, ← mul_assoc]
    exact norm_mul_le_of_le (h x) (by linarith [norm_le_pi_norm x i])

theorem exists_bound {r : ℝ} (hr : 0 < r) {I : ℝ≥0∞} (hI : I ≠ ∞) : ∃ c : NNReal, ∀ (g b : (Fin d → ℂ) → ℂ) x,
    DifferentiableOn ℂ b (ball x r) → (∀ y ∈ ball x r, b y ≠ 0 → DifferentiableAt ℂ g y) → b x ≠ 0 →
      ∫⁻ y in ball x r ∩ {y | b y ≠ 0}, ‖g y‖ₑ ^ 2 ≤ I → ‖g x‖ ≤ c := by
  have h0 := (measure_ball_pos volume (0 : Fin d → ℂ) hr).ne'
  refine ⟨⟨√(I / volume (ball (0 : Fin d → ℂ) r)).toReal, by positivity⟩, fun g b x hb hg hx h => Real.le_sqrt_of_sq_le ?_⟩
  have := (sq_mul_volume_le_lintegral hb hg hx).trans h
  rw [Measure.addHaar_ball_center, ← ENNReal.le_div_iff_mul_le (.inl h0) (.inr hI)] at this
  simpa using ENNReal.toReal_mono (ENNReal.div_ne_top hI h0) this

theorem exists_degree (Δ : MvPolynomial (Fin d) ℂ) (n : ℕ) : ∃ N, ∀ g : (Fin d → ℂ) → ℂ,
    (∀ x, MvPolynomial.eval x Δ ≠ 0 → DifferentiableAt ℂ g x) →
    ∫⁻ x, ENNReal.ofReal ((‖g x‖ / (2 + ‖x‖) ^ n) ^ 2) ≠ ∞ →
      ∃ c : (Fin d → Fin N) → ℂ, ∀ x, MvPolynomial.eval x Δ ^ 2 * g x = ∑ k, c k * ∏ i, x i ^ (k i : ℕ) := by
  obtain ⟨a, m, ha⟩ := exists_norm_eval_le (Δ ^ 2)
  refine ⟨m + n + 1, fun g hg hi => exists_coefficients fun x i => ?_⟩
  have hΔ : Differentiable ℂ fun x => MvPolynomial.eval x Δ := fun x =>
    (AnalyticOnNhd.eval_mvPolynomial Δ x trivial).differentiableAt
  obtain ⟨c, hc⟩ := exists_bound (d := d) one_pos hi
  have hb x : ‖MvPolynomial.eval x Δ ^ 2 * g x‖ ≤ ‖MvPolynomial.eval x Δ ^ 2‖ * (c * (3 + ‖x‖) ^ n) := by
    by_cases hx : MvPolynomial.eval x Δ = 0
    · simp [hx]
    have hn y : ‖((3 + ‖x‖) ^ n)⁻¹ • g y‖ = ‖g y‖ / (3 + ‖x‖) ^ n := by
      rw [norm_smul_of_nonneg (by positivity), inv_mul_eq_div]
    refine norm_mul_le_of_le le_rfl ?_
    rw [← div_le_iff₀ (by positivity), ← hn]
    refine hc (fun y => ((3 + ‖x‖) ^ n)⁻¹ • g y) _ x hΔ.differentiableOn (fun y _ h => (hg y h).fun_const_smul _) hx
      ((lintegral_mono_set inter_subset_left).trans ((setLIntegral_mono' measurableSet_ball fun y hy => ?_).trans
        (setLIntegral_le_lintegral _ _)))
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hn]
    have : 2 + ‖y‖ ≤ 3 + ‖x‖ := by linarith [norm_lt_of_mem_ball hy]
    gcongr ENNReal.ofReal ((_ / ?_ ^ n) ^ 2)
  have hd : Differentiable ℂ fun x => MvPolynomial.eval x Δ ^ 2 * g x := fun x => by
    by_cases hx : MvPolynomial.eval x Δ = 0
    swap
    · exact ((hΔ x).pow 2).mul (hg x hx)
    refine (IsBigO.hasFDerivAt ((IsBigO.of_norm_le hb).trans ?_) one_lt_two).differentiableAt
    simpa [hx] using ((hΔ x).isBigO_sub.norm_norm.pow 2).mul
      (((by fun_prop : Continuous fun x : Fin d → ℂ => c * (3 + ‖x‖) ^ n).tendsto x).isBigO_one ℝ)
  refine exists_polynomial (hd.fun_comp fun z => (hasDerivAt_update x i z).differentiableAt)
    (squeeze_zero_norm' ?_ (tendsto_norm_cobounded_atTop.const_div_atTop (a * c * 2 ^ (m + n) : ℝ)))
  filter_upwards [eventually_cobounded_le_norm 3, eventually_cobounded_le_norm ‖x‖] with z h3 hx
  have h1 : ‖Function.update x i z‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    ((Function.forall_update_iff x fun _ w => ‖w‖ ≤ ‖z‖).2 ⟨le_rfl, fun j _ => (norm_le_pi_norm x j).trans hx⟩)
  have h2 : 3 + ‖Function.update x i z‖ ≤ 2 * ‖z‖ := by linarith
  grw [norm_div, hb, ← map_pow, ha, h2, h2, norm_pow]
  refine le_of_eq ?_
  field_simp
  ring

end Liouville

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
