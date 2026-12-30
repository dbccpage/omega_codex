import Gln.ForMathlib.LFunction.Hecke.GammaFactor
import Gln.ForMathlib.LFunction.Hecke.Series
import Gln.ForMathlib.LFunction.Hecke.Theta
later_mathlib

open Complex MeasureTheory NumberField.ArakelovClassGroup Set

theorem integral_posPart_mul_exp {s : ℂ} (hs : 1 < s.re) :
    ∫ t : ℝ, ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t) = 1 / (s * (s - 1)) := by
  have pos : 0 < s.re ∧ 0 < (s - 1).re := ⟨one_pos.trans hs, by simpa⟩
  calc _ = ∫ t : ℝ in Iic 0, exp ((s - 1) * t) - exp (s * t) := by
        rw [← integral_indicator measurableSet_Iic]
        congr with t
        obtain le | lt := le_or_gt t 0
        · simp [le, sub_mul, exp_sub, exp_neg, field]
        · simp [lt, lt.le]
    _ = 1 / (s - 1) - 1 / s := by
        rw [integral_sub (integrableOn_exp_mul_complex_Iic pos.2 0)
          (integrableOn_exp_mul_complex_Iic pos.1 0)]
        simp [integral_exp_mul_complex_Iic, pos, -sub_re]
    _ = _ := by field [ne_zero_of_re_pos pos.1, ne_zero_of_re_pos pos.2]

namespace NumberField

variable {F : Type*} [Field F] [NumberField F] (D : ArakelovClassGroup F)

noncomputable def truncatedTheta : ℝ :=
  min ‖theta 1 D‖ (Real.exp (-D.logCovolume) * ‖theta 1 (canonical F - D)‖)

theorem truncatedTheta_canonical_sub :
    truncatedTheta (canonical F - D) = Real.exp D.logCovolume * truncatedTheta D := by
  simp [truncatedTheta, mul_min_of_nonneg, Real.exp_nonneg, Real.exp_neg, min_comm]

theorem truncatedTheta_eq :
    truncatedTheta D = ‖theta 1 D‖ - (Real.exp (-D.logCovolume) - 1)⁺ := by
  have reflected : Real.exp (-D.logCovolume) * ‖theta 1 (canonical F - D)‖ =
      ‖theta 1 D‖ - (Real.exp (-D.logCovolume) - 1) := by
    rw [eq_sub_of_add_eq (norm_theta_canonical_sub D), Real.exp_neg]
    field
  rw [truncatedTheta, reflected, posPart_def, sub_sup, sub_zero, min_comm]

variable (F)

theorem exists_entire_completed_dedekindZeta : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * (dedekindGammaFactor F s * dedekindZeta F s)) ∧
    ∃ (E : ℂ → ℂ) (h : NNReal), (∀ s, ξ s = s * (s - 1) * E s + h) ∧ (∀ s, E (1 - s) = E s) ∧
      ∀ b : ℝ, 1 < b → ∀ s : ℂ, s.re ∈ Icc (1 - b) b → ‖E s‖ ≤ (E b).re := by
  obtain ⟨ν, _, _, hecke⟩ := hecke_integral_formula F
  let X := logCovolume (K := F)
  have hX : Measurable X := measurable_logCovolume
  replace hecke {s : ℂ} (hs : 1 < s.re) : Integrable (fun D => theta 1 D * exp (s * X D)) ν ∧
      ∫ D, theta 1 D * exp (s * X D) ∂ν = dedekindGammaFactor F s * dedekindZeta F s :=
    hecke (one_pos.trans hs) (by simpa using hasSum_exp_neg_mul_degree_dedekindZeta F hs)
  let P (s : ℂ) (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
  let G (s : ℂ) (D) := truncatedTheta D * exp (s * X D)
  have split (s D) : G s D = theta 1 D * exp (s * X D) - P s (X D) := by
    simp [G, P, X, truncatedTheta_eq, sub_mul]
  have nonneg (D : ArakelovClassGroup F) : 0 ≤ truncatedTheta D := le_min (by simp) (by positivity)
  have dominated (s D) : ‖P s (X D)‖ ≤ ‖theta 1 D * exp (s * X D)‖ := by
    simpa [P, X, norm_exp, Real.exp_pos, abs_of_nonneg, truncatedTheta_eq] using nonneg D
  have polar {s : ℂ} (hs : 1 < s.re) : Integrable (fun D => P s (X D)) ν :=
    (hecke hs).1.mono (by fun_prop) (.of_forall (dominated s))
  have reflect (s D) : G (1 - s) D = G s (canonical F - D) := by
    simp [G, X, truncatedTheta_canonical_sub, sub_mul, exp_sub, exp_neg, field]
  have right (s : ℂ) (hs : 1 < s.re) : Integrable (G s) ν := by
    rw [funext (split s)]
    exact (hecke hs).1.sub (polar hs)
  have left (s : ℂ) (hs : 1 < s.re) : Integrable (G (1 - s)) ν := by
    rw [funext (reflect s)]
    exact (right s hs).comp_sub_left (canonical F)
  let E (s) := ∫ D, G s D ∂ν
  have functional (s) : E (1 - s) = E s := by simp only [E, reflect, integral_sub_left_eq_self]
  have entire : Differentiable ℂ E := differentiable_integral_mul_exp hX right left
  obtain ⟨h, law : ν.map X = h • volume⟩ := exists_map_logCovolume_eq_smul (f := P 2) (by fun_prop)
    (x := -1) (by simp [P, sub_eq_zero, -ofReal_sub]) (polar (by simp))
  have poles {s : ℂ} (hs : 1 < s.re) : ∫ D, P s (X D) ∂ν = h / (s * (s - 1)) := by
    rw [← integral_map hX.aemeasurable (by fun_prop), law, integral_smul_nnreal_measure,
      integral_posPart_mul_exp hs, NNReal.smul_def, real_smul, mul_one_div]
  refine ⟨fun s => s * (s - 1) * E s + h, by fun_prop, fun s hs => ?_, E, h, fun _ => rfl,
    functional, fun b hb s hs => ?_⟩
  · simp only [E, split, integral_sub (hecke hs).1 (polar hs), (hecke hs).2, poles hs]
    field [ne_zero_of_one_lt_re hs, sub_ne_zero.2 (ne_of_apply_ne re (y := 1) hs.ne')]
  · have ends : ‖E s‖ ≤ max (∫ D, ‖G (1 - b : ℝ) D‖ ∂ν) (∫ D, ‖G b D‖ ∂ν) :=
      norm_integral_mul_exp_le (by simpa using left b hb) (right b hb) hs
    have positive : E b = ∫ D, ‖G b D‖ ∂ν := by
      simp [E, G, ← integral_complex_ofReal, norm_exp, abs_of_nonneg, nonneg]
    simpa [positive, reflect, integral_sub_left_eq_self (‖G b ·‖)] using ends

noncomputable def dedekindXi : ℂ → ℂ := (exists_entire_completed_dedekindZeta F).choose

@[fun_prop]
theorem differentiable_dedekindXi :
    Differentiable ℂ (dedekindXi F) := (exists_entire_completed_dedekindZeta F).choose_spec.1

theorem dedekindXi_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindXi F s = s * (s - 1) * (dedekindGammaFactor F s * dedekindZeta F s) :=
  (exists_entire_completed_dedekindZeta F).choose_spec.2.1 s hs

theorem dedekindXi_one_sub (s : ℂ) : dedekindXi F (1 - s) = dedekindXi F s := by
  obtain ⟨-, -, E, h, eq, symmetric, -⟩ := (exists_entire_completed_dedekindZeta F).choose_spec
  simp only [dedekindXi, eq, symmetric]
  ring

theorem norm_dedekindXi_sub_le {s : ℂ} {r : ℝ} (hs : ‖s - 1‖ ≤ r) (hr : r ≤ 5) :
    ‖dedekindXi F s - dedekindXi F 1‖ ≤
      (r + 1) * r / 30 * (‖dedekindXi F 6‖ - ‖dedekindXi F 1‖) := by
  obtain ⟨-, -, E, h, eq : ∀ s, dedekindXi F s = _, -, largest⟩ :=
    (exists_entire_completed_dedekindZeta F).choose_spec
  have near : |s.re - 1| ≤ r := by simpa using (abs_re_le_norm _).trans hs
  have at_six : 30 * (E 6).re + h ≤ ‖dedekindXi F 6‖ :=
    le_of_eq_of_le (by norm_num [eq]) (re_le_norm _)
  have factor : ‖s‖ ≤ r + 1 := by grw [norm_le_norm_sub_add s 1, hs, norm_one]
  calc _ = ‖s * (s - 1) * E s‖ := by simp [eq]
    _ ≤ (r + 1) * r * (E 6).re :=
        norm_mul_le_of_le (norm_mul_le_of_le factor hs) (largest 6 (by simp) s (by grind))
    _ ≤ _ := by
        have nonneg := (norm_nonneg _).trans hs
        grw [← at_six]
        simp [eq, field]

end NumberField
