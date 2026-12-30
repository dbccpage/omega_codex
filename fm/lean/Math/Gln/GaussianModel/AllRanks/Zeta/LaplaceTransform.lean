import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

namespace Grand.Zeta

open MeasureTheory Filter Topology Finset

variable {B B' : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup B'] [NormedSpace ℂ B'] {p q : ℝ → B} {s c : ℂ} {o : ℕ} {a : ℝ}

def Fast (p : ℝ → B) : Prop := ∀ σ : ℝ, Integrable fun u => Real.exp (σ * u) • p u

def moment (p : ℝ → B) (j : ℕ) (s : ℂ) : B := ∫ u : ℝ, ((u : ℂ) ^ j * Complex.exp (s * u)) • p u

theorem moment_mul (p : ℝ → B) (j s) : moment (fun u => u • p u) j s = moment p (j + 1) s := by
  unfold moment; congr 1; ext u
  dsimp only; rw [← Complex.coe_smul, smul_smul]; congr 1; ring

theorem moment_smul (c : ℂ) (p : ℝ → B) (j s) : moment (fun u => c • p u) j s = c • moment p j s := by
  simp only [moment, smul_comm _ c, integral_smul]

theorem moment_neg (p : ℝ → B) (j s) : moment (fun u => -p u) j s = -moment p j s := by simp [moment, integral_neg]

theorem exp_abs_le (σ u : ℝ) : Real.exp (σ * u + |u|) ≤ Real.exp ((σ + 1) * u) + Real.exp ((σ - 1) * u) := by
  obtain h | h := abs_choice u <;> rw [h]
  · exact le_add_of_le_of_nonneg (by rw [add_one_mul]) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (by rw [sub_one_mul, sub_eq_add_neg])

namespace Fast

theorem measurable (h : Fast p) : AEStronglyMeasurable p := by simpa using (h 0).1
theorem add (h : Fast p) (k : Fast q) : Fast fun u => p u + q u := fun σ => by simpa only [smul_add] using! (h σ).add (k σ)
theorem smul (h : Fast p) (c : ℂ) : Fast fun u => c • p u := fun σ => by simpa only [smul_comm _ c] using! (h σ).smul c
theorem neg (h : Fast p) : Fast fun u => -p u := by simpa using h.smul (-1)
theorem sub (h : Fast p) (k : Fast q) : Fast fun u => p u - q u := by simpa only [sub_eq_add_neg] using h.add k.neg
theorem map (h : Fast p) (L : B →L[ℂ] B') : Fast fun u => L (p u) := fun σ => by simpa using L.integrable_comp (h σ)

theorem two_sided (h : Fast p) (σ : ℝ) : Integrable fun u => Real.exp (σ * u + |u|) * ‖p u‖ :=
  ((h (σ + 1)).norm.add (h (σ - 1)).norm).mono' (.mul (by fun_prop) h.measurable.norm) <| .of_forall fun u => by
    simp only [norm_mul, norm_smul, Pi.add_apply, Real.norm_eq_abs, Real.abs_exp, abs_norm, ← add_mul]
    grw [exp_abs_le]

theorem mul (h : Fast p) : Fast fun u => u • p u := fun σ =>
  (h.two_sided σ).mono' ((continuous_const_mul σ).rexp.aestronglyMeasurable.smul (aestronglyMeasurable_id.smul h.measurable)) <| .of_forall fun u => by
    simp only [norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.exp_add, ← mul_assoc]
    gcongr; linarith [Real.add_one_le_exp |u|]

theorem integrable (h : Fast p) (j : ℕ) (s : ℂ) : Integrable fun u : ℝ => ((u : ℂ) ^ j * Complex.exp (s * u)) • p u := by
  induction j generalizing p with
  | zero => exact (h s.re).mono (.smul (by fun_prop) h.measurable) (.of_forall fun u => by simp [norm_smul, Complex.norm_exp])
  | succ j ih =>
    refine (ih h.mul).congr (.of_forall fun u => ?_)
    dsimp only; rw [← Complex.coe_smul, smul_smul]; congr 1; ring

theorem shift (h : Fast p) (a : ℝ) : Fast fun u => p (a + u) := fun σ =>
  (((h σ).comp_add_left a).smul (Real.exp (-(σ * a)))).congr <| .of_forall fun u => by
    simp only [Pi.smul_apply, smul_smul, ← Real.exp_add]; congr 2; ring

theorem moment_add (h : Fast p) (k : Fast q) (j s) : moment (fun u => p u + q u) j s = moment p j s + moment q j s := by
  simp only [moment, smul_add, integral_add (h.integrable j s) (k.integrable j s)]

theorem moment_sub (h : Fast p) (k : Fast q) (j s) : moment (fun u => p u - q u) j s = moment p j s - moment q j s := by
  simp only [sub_eq_add_neg, h.moment_add k.neg, moment_neg]

theorem moment_map [CompleteSpace B] [CompleteSpace B'] (h : Fast p) (L : B →L[ℂ] B') (j s) : moment (fun u => L (p u)) j s = L (moment p j s) := by
  simp only [moment, ← L.integral_comp_comm (h.integrable j s), map_smul]

theorem moment_shift (h : Fast p) (a : ℝ) (j s) : moment (fun u => p (a + u)) j s =
    Complex.exp (-(s * a)) • ∑ i ∈ range (j + 1), ((-a : ℂ) ^ (j - i) * j.choose i) • moment p i s := by
  simp only [moment, ← integral_smul]
  rw [← integral_finsetSum _ fun i _ => by exact (h.integrable i s).smul ((-a : ℂ) ^ (j - i) * j.choose i), ← integral_smul, ← integral_add_right_eq_self _ (-a)]
  congr 1; ext u
  simp only [add_neg_cancel_comm_assoc, smul_smul, ← sum_smul, Complex.ofReal_add, Complex.ofReal_neg, add_pow, mul_add, Complex.exp_add, sum_mul, mul_sum, mul_neg]
  congr 2; ext i; ring

theorem hasDerivAt (h : Fast p) (j s) : HasDerivAt (moment p j) (moment p (j + 1) s) s := by
  induction j generalizing p with
  | succ j ih => simpa only [funext (moment_mul p _)] using ih h.mul
  | zero =>
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z (u : ℝ) => ((u : ℂ) ^ (0 + 1) * Complex.exp (z * u)) • p u)
      (Metric.ball_mem_nhds s one_pos) (.of_forall fun z => (h.integrable 0 z).1) (h.integrable 0 s) (h.integrable 1 s).1
      (.of_forall fun u z m => ?_) (h.mul.two_sided s.re) (.of_forall fun u z _ => ?_)).2
    · have := (Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 m).le
      simp only [norm_smul, zero_add, pow_one, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_mul_ofReal, mul_comm ‖u‖ (Real.exp _), mul_assoc]
      gcongr
      have := (le_abs_self _).trans ((abs_mul _ u).trans_le (mul_le_of_le_one_left (abs_nonneg _) this))
      rw [Complex.sub_re] at this; linarith
    · simpa [mul_comm] using ((hasDerivAt_id z).mul_const (u : ℂ)).cexp.smul_const (p u)

theorem differentiable (h : Fast p) (j) : Differentiable ℂ (moment p j) := fun s => (h.hasDerivAt j s).differentiableAt

theorem iteratedDeriv_eq (h : Fast p) (j) : iteratedDeriv j (moment p 0) = moment p j := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih => rw [iteratedDeriv_succ, ih]; exact funext fun s => (h.hasDerivAt j s).deriv

theorem moment_eq_zero (h : Fast p) (ne : c ≠ Complex.exp (s * a)) (z : ∀ j ≤ o, moment (fun u => p u - c • p (a + u)) j s = 0) :
    ∀ j ≤ o, moment p j s = 0 := by
  intro j
  induction j using Nat.strong_induction_on with | _ j ih
  intro l
  have e := z j l
  rw [h.moment_sub ((h.shift a).smul c), moment_smul, h.moment_shift, sum_range_succ,
    sum_eq_zero fun i m => by rw [ih i (mem_range.1 m) ((mem_range.1 m).le.trans l), smul_zero]] at e
  refine (smul_eq_zero_iff_right (r := 1 - c * Complex.exp (-(s * a))) fun k => ne ?_).1 (by simpa [sub_smul, smul_smul] using e)
  rwa [sub_eq_zero, Complex.exp_neg, eq_comm, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at k

theorem moment_difference (h : Fast p) (ne : a ≠ 0) (z : ∀ j ≤ o, moment (fun u => p u - Complex.exp (s * a) • p (a + u)) j s = 0) :
    moment (fun u => p u - Complex.exp (s * a) • p (a + u)) (o + 1) s = ((o + 1) * a : ℂ) • moment p o s := by
  induction o using Nat.strong_induction_on with | _ o ih
  have (i) (l : i < o) : moment p i s = 0 := by
    have := (ih i l fun j k => z j (by omega)).symm.trans (z _ l)
    exact (smul_eq_zero_iff_right (mul_ne_zero (Nat.cast_add_one_ne_zero i) (mod_cast ne))).1 this
  rw [h.moment_sub ((h.shift a).smul _), moment_smul, h.moment_shift, sum_range_succ, sum_range_succ,
    sum_eq_zero fun i m => by rw [this i (mem_range.1 m), smul_zero], smul_smul, ← Complex.exp_add]
  simp [mul_comm]

end Fast

theorem integrable_exp_neg_abs : Integrable fun u : ℝ => Real.exp (-|u|) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_Iic 0).congr_fun (fun u m => by rw [abs_of_nonpos m, neg_neg]) measurableSet_Iic).union
    ((integrableOn_exp_neg_Ioi 0).congr_fun (fun u (m : 0 < u) => by simp [abs_of_pos m]) measurableSet_Ioi)

theorem le_exp_neg_abs {b : ℝ → ℝ} (h : ∀ σ, ∃ C, ∀ u, b u ≤ C * Real.exp (σ * u)) (σ : ℝ) : ∃ C, ∀ u, Real.exp (σ * u) * b u ≤ C * Real.exp (-|u|) := by
  obtain ⟨C, c⟩ := h (-σ - 1)
  obtain ⟨D, d⟩ := h (-σ + 1)
  refine ⟨max C D, fun u => ?_⟩
  obtain e | e := abs_choice u <;> rw [e]
  · grw [c, ← le_max_left, mul_left_comm, ← Real.exp_add]; apply le_of_eq; ring_nf
  · grw [d, ← le_max_right, mul_left_comm, ← Real.exp_add]; apply le_of_eq; ring_nf

theorem fast_of_le (m : AEStronglyMeasurable p) (h : ∀ σ, ∃ C, ∀ u, ‖p u‖ ≤ C * Real.exp (σ * u)) : Fast p := fun σ =>
  have ⟨C, c⟩ := le_exp_neg_abs h σ
  (integrable_exp_neg_abs.const_mul C).mono' ((continuous_const_mul σ).rexp.aestronglyMeasurable.smul m) (.of_forall fun u => by simpa [norm_smul] using c u)

end Grand.Zeta
