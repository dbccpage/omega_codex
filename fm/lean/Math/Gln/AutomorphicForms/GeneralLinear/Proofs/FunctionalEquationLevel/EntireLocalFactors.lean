import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.GammaDuplication

open Filter Complex Polynomial
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFunctionalEquation₃
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker

def pq (r : ℝ) (P : ℂ[X]) (s : ℂ) : ℂ := P.eval ((r : ℂ) ^ (-s))

theorem differentiable_polynomial_cpow (r : ℝ) (hr : 2 ≤ r) (P : ℂ[X]) : Differentiable ℂ (pq r P) := by
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  have h1 : Differentiable ℂ fun s : ℂ => (r : ℂ) ^ (-s) := fun s =>
    (differentiableAt_id.neg).const_cpow (Or.inl h0)
  exact fun s => (P.differentiable.differentiableAt).comp s (h1 s)

theorem nrm (r : ℝ) (hr : 2 ≤ r) (s : ℂ) : ‖(r : ℂ) ^ (-s)‖ = Real.exp (-(Real.log r * s.re)) := by
  have h0 : 0 < r := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, Real.rpow_def_of_pos h0]
  simp

theorem ev_le (P : ℂ[X]) (x : ℂ) (Y : ℝ) (hY : 1 ≤ Y) (hx : ‖x‖ ≤ Y) :
    ‖P.eval x‖ ≤ (∑ i ∈ P.support, ‖P.coeff i‖) * Y ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hx i).trans (pow_le_pow_right₀ hY (Polynomial.le_natDegree_of_mem_supp i hi))

theorem bs_pq (r : ℝ) (hr : 2 ≤ r) (P : ℂ[X]) : IsEntireBoundedInStrips (pq r P) := by
  refine ⟨differentiable_polynomial_cpow r hr P, fun a _ => ⟨_, fun s ha _ => ev_le P _ (Real.exp (Real.log r * |a|)) ?_ ?_⟩⟩
  · exact Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (abs_nonneg _))
  · rw [nrm r hr]
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
    have h2 : -|a| ≤ s.re := (neg_abs_le a).trans ha
    nlinarith

theorem exists_norm_pq_le_mul_exp (r : ℝ) (hr : 2 ≤ r) (P : ℂ[X]) : ∃ C : ℝ, ∀ s, ‖pq r P s‖ ≤ C * Real.exp (C * ‖s‖) := by
  have h1 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  set K := ∑ i ∈ P.support, ‖P.coeff i‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set N : ℝ := Real.log r * P.natDegree with hN
  have hN0 : 0 ≤ N := mul_nonneg h1 (Nat.cast_nonneg _)
  refine ⟨max K N, fun s => ?_⟩
  have h := ev_le P ((r : ℂ) ^ (-s)) (Real.exp (Real.log r * ‖s‖))
    (Real.one_le_exp (mul_nonneg h1 (norm_nonneg _))) (by
      rw [nrm r hr]
      apply Real.exp_le_exp.mpr
      have h2 : -‖s‖ ≤ s.re := (abs_le.mp (Complex.abs_re_le_norm s)).1
      nlinarith)
  refine h.trans ?_
  rw [← Real.exp_nat_mul]
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hK0.trans (le_max_left _ _))
  have : N * ‖s‖ ≤ max K N * ‖s‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  rw [hN] at this
  linarith

theorem exists_pq_ne_zero (r : ℝ) (hr : 2 ≤ r) (P : ℂ[X]) (hP : P ≠ 0) : ∃ z, pq r P z ≠ 0 := by
  have h2 : P * X ≠ 0 := mul_ne_zero hP X_ne_zero
  obtain ⟨x, hx⟩ : ∃ x, (P * X).eval x ≠ 0 := by
    by_contra h
    push Not at h
    exact h2 (Polynomial.funext fun x => by simpa using h x)
  rw [eval_mul, eval_X] at hx
  have hx0 : x ≠ 0 := right_ne_zero_of_mul hx
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  have hl : Complex.log (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (by linarith)]
    exact_mod_cast (Real.log_pos (by linarith)).ne'
  refine ⟨-(Complex.log x / Complex.log r), ?_⟩
  unfold pq
  rw [Complex.cpow_def_of_ne_zero h0, neg_neg, mul_div_cancel₀ _ hl, Complex.exp_log hx0]
  exact left_ne_zero_of_mul hx

theorem FO_of_BS {E : ℂ → ℂ} (h : IsEntireBoundedInStrips E) : IsEntireFiniteOrderInStrips E := by
  refine ⟨h.1, fun A => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (-A) A
  refine ⟨|C|, 0, fun s hs => ?_⟩
  have := hC s (abs_le.mp hs).1 (abs_le.mp hs).2
  refine this.trans ((le_abs_self C).trans ?_)
  have h1 : (1 : ℝ) ≤ Real.exp ((1 + ‖s‖) ^ (0 : ℝ)) := Real.one_le_exp (by simp)
  nlinarith [abs_nonneg C]

theorem FO_sub_const (w : ℂ) : IsEntireFiniteOrderInStrips fun s => s - w := by
  refine ⟨by fun_prop, fun _ => ⟨1 + ‖w‖, 1, fun s _ => ?_⟩⟩
  rw [Real.rpow_one]
  have h1 : 1 + ‖s‖ + 1 ≤ Real.exp (1 + ‖s‖) := Real.add_one_le_exp _
  have h2 := norm_sub_le s w
  nlinarith [norm_nonneg s, norm_nonneg w]

theorem finiteOrder_pow₂ (fo : GeneralLinearForms.ConverseTheoremPreliminaries.FiniteOrderInStripsRules) {E : ℂ → ℂ} (h : IsEntireFiniteOrderInStrips E) (m : ℕ) : IsEntireFiniteOrderInStrips fun s => E s ^ m := by
  induction m with
  | zero => simpa using fo.2.2.1 1
  | succ n ih =>
    have := fo.1 _ _ ih h
    simp only [pow_succ]
    exact this

theorem cc_diff {H : ℂ → ℂ} (h : Differentiable ℂ H) : Differentiable ℂ fun s => conj (H (conj s)) := by
  intro s
  have := (h (conj s)).conj_conj
  rw [Complex.conj_conj] at this
  exact this

end GeneralLinearForms.Proofs₂.LevelFunctionalEquation₃
