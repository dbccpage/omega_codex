import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.LebesgueScaling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {p q : ℕ}

def ev (P : MvPolynomial (Fin p × Fin q) ℂ) (x : Fin p → Fin q → ℝ) : ℂ := MvPolynomial.eval (fun r => (x r.1 r.2 : ℂ)) P
def sq (x : Fin p → Fin q → ℝ) : ℝ := ∑ a, ∑ b, x a b ^ 2
def ga (x : Fin p → Fin q → ℝ) : ℝ := Real.exp (-Real.pi * sq x)

theorem ev_add (P Q : MvPolynomial (Fin p × Fin q) ℂ) (x) : ev (P + Q) x = ev P x + ev Q x := map_add _ _ _
theorem ev_mul (P Q : MvPolynomial (Fin p × Fin q) ℂ) (x) : ev (P * Q) x = ev P x * ev Q x := map_mul _ _ _
theorem ev_C (c : ℂ) (x : Fin p → Fin q → ℝ) : ev (MvPolynomial.C c) x = c := MvPolynomial.eval_C _
theorem ev_X (r : Fin p × Fin q) (x : Fin p → Fin q → ℝ) : ev (MvPolynomial.X r) x = x r.1 r.2 := MvPolynomial.eval_X _
theorem ev_one (x : Fin p → Fin q → ℝ) : ev 1 x = 1 := map_one _
theorem ev_zero (x : Fin p → Fin q → ℝ) : ev 0 x = 0 := map_zero _

theorem ent_le (x : Fin p → Fin q → ℝ) (a b) : ‖x a b‖ ≤ ‖x‖ := (norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)

theorem ev_cont (P : MvPolynomial (Fin p × Fin q) ℂ) : Continuous (ev P) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact (continuous_const (y := c)).congr fun x => (ev_C c x).symm
  | add P Q hP hQ => exact (hP.add hQ).congr fun x => (ev_add P Q x).symm
  | mul_X P r hP =>
    have h1 : Continuous fun x : Fin p → Fin q → ℝ => ((x r.1 r.2 : ℝ) : ℂ) := by fun_prop
    refine (hP.mul h1).congr fun x => ?_
    rw [ev_mul, ev_X]; rfl

theorem sq_cont : Continuous (sq : (Fin p → Fin q → ℝ) → ℝ) := by
  unfold sq
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (((continuous_apply b).comp (continuous_apply a))).pow 2

theorem continuous_ga₃ : Continuous (ga : (Fin p → Fin q → ℝ) → ℝ) := Real.continuous_exp.comp (continuous_const.mul sq_cont)

theorem grow (P : MvPolynomial (Fin p × Fin q) ℂ) : ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖ev P x‖ ≤ C * (1 + ‖x‖) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, ‖c‖, norm_nonneg _, fun x => by rw [ev_C, pow_zero, mul_one]⟩
  | add P Q hP hQ =>
    obtain ⟨d1, C1, h1, hP⟩ := hP
    obtain ⟨d2, C2, h2, hQ⟩ := hQ
    refine ⟨d1 + d2, C1 + C2, add_nonneg h1 h2, fun x => ?_⟩
    have h0 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    rw [ev_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hP x).trans ?_) ((hQ x).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h0 (Nat.le_add_right _ _)) h1
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h0 (Nat.le_add_left _ _)) h2
  | mul_X P r hP =>
    obtain ⟨d1, C1, h1, hP⟩ := hP
    refine ⟨d1 + 1, C1, h1, fun x => ?_⟩
    rw [ev_mul, ev_X, norm_mul, pow_succ, ← mul_assoc, Complex.norm_real]
    exact mul_le_mul (hP x) ((ent_le x _ _).trans (by linarith)) (norm_nonneg _) (by positivity)

theorem sq_ge (x : Fin p → Fin q → ℝ) : ‖x‖ ^ 2 ≤ sq x := by
  have h0 : 0 ≤ sq x := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have h1 : ‖x‖ ≤ Real.sqrt (sq x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b => ?_
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact (Finset.single_le_sum (f := fun b => x a b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, x a b ^ 2) (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ a))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (sq x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = sq x := Real.sq_sqrt h0

theorem decay (P : MvPolynomial (Fin p × Fin q) ℂ) (N : ℕ) : ∃ C, ∀ x, ‖ev P x * (ga x : ℂ)‖ * (1 + ‖x‖) ^ N ≤ C := by
  obtain ⟨d, C, hC, h⟩ := grow P
  refine ⟨C * ((d + N).factorial * Real.exp 2), fun x => ?_⟩
  set t := ‖x‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have h1 : (1 + t) ^ (d + N) ≤ (d + N).factorial * Real.exp (1 + t) := by
    have := Real.pow_div_factorial_le_exp (1 + t) (by linarith) (d + N)
    rwa [div_le_iff₀' (by positivity)] at this
  have h2 : ga x ≤ Real.exp (-(t ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have := sq_ge x
    have hp := Real.pi_gt_three
    have h0 : 0 ≤ sq x := le_trans (by positivity) this
    nlinarith
  have h3 : Real.exp (1 + t) * Real.exp (-(t ^ 2)) ≤ Real.exp 2 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t - 1)])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ ga x from (Real.exp_pos _).le)]
  calc ‖ev P x‖ * ga x * (1 + t) ^ N ≤ (C * (1 + t) ^ d) * Real.exp (-(t ^ 2)) * (1 + t) ^ N := by
        have hg : 0 ≤ ga x := (Real.exp_pos _).le
        gcongr
        exact h x
    _ = C * ((1 + t) ^ (d + N) * Real.exp (-(t ^ 2))) := by rw [pow_add]; ring
    _ ≤ C * (((d + N).factorial * Real.exp (1 + t)) * Real.exp (-(t ^ 2))) := by gcongr
    _ ≤ C * ((d + N).factorial * Real.exp 2) := by
        rw [mul_assoc]; gcongr

theorem intg (P : MvPolynomial (Fin p × Fin q) ℂ) : Integrable (fun x => ev P x * (ga x : ℂ)) (muM volume p q) := by
  unfold muM
  set M : ℕ := Module.finrank ℝ (Fin p → Fin q → ℝ) + 1 with hM
  obtain ⟨C, hC⟩ := decay P M
  have h := integrable_one_add_norm (E := Fin p → Fin q → ℝ) (μ := Measure.pi fun _ => Measure.pi fun _ => volume) (r := M)
    (by rw [hM]; push_cast; linarith)
  refine (h.const_mul C).mono' ((ev_cont P).mul (continuous_ofReal.comp continuous_ga₃)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact hC x
end

end GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
