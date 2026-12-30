import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.GammaReflection

open Filter Complex MeasureTheory
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierTransformSmoothAtInfinity

abbrev Sm (f : ℝ → ℂ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

def J (j : ℕ) (g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) ^ j * g (t * x)

theorem smooth_deriv₂ {g : ℝ → ℂ} (hg : Sm g) : Sm (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
theorem differentiable_of_smooth {g : ℝ → ℂ} (hg : Sm g) : Differentiable ℝ g := (contDiff_infty_iff_deriv.1 hg).1

theorem hasDerivAt_J (j : ℕ) {g : ℝ → ℂ} (hg : Sm g) (x₀ : ℝ) : HasDerivAt (J j g) (J (j + 1) (deriv g) x₀) x₀ := by
  have hc : Continuous g := hg.continuous
  have hc' : Continuous (deriv g) := (smooth_deriv₂ hg).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|x₀| + 1)) (b := |x₀| + 1)).exists_bound_of_continuousOn hc'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun x t => (t : ℂ) ^ j * g (t * x)) (F' := fun x t => (t : ℂ) ^ (j + 1) * deriv g (t * x)) (x₀ := x₀)
    (s := Metric.ball x₀ 1) (bound := fun _ => M) (Metric.ball_mem_nhds _ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ j * g (t * x)).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ j * g (t * x₀)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ (j + 1) * deriv g (t * x₀)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hx' : |x| ≤ |x₀| + 1 := by
      have : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      have := abs_sub_abs_le_abs_sub x x₀
      linarith
    have htx : |t * x| ≤ |x₀| + 1 := by
      rw [abs_mul, abs_of_pos ht.1]
      calc t * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ ≤ _ := by linarith
    have h1 : ‖(t : ℂ) ^ (j + 1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact pow_le_one₀ ht.1.le ht.2
    have h2 := hM (t * x) (abs_le.1 htx)
    rw [norm_mul]
    calc _ ≤ 1 * M := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = M := one_mul _
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ x _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => t * x) t x := by simpa using (hasDerivAt_id x).const_mul t
    have h2 : HasDerivAt (fun x : ℝ => (t : ℂ) ^ j * g (t * x)) ((t : ℂ) ^ j * (t • deriv g (t * x))) x :=
      ((differentiable_of_smooth hg (t * x)).hasDerivAt.scomp x h1).const_mul ((t : ℂ) ^ j)
    rw [show (t : ℂ) ^ (j + 1) * deriv g (t * x) = (t : ℂ) ^ j * (t • deriv g (t * x)) by rw [Complex.real_smul]; ring]
    exact h2

theorem J_deriv (j : ℕ) {g : ℝ → ℂ} (hg : Sm g) : deriv (J j g) = J (j + 1) (deriv g) := funext fun x => (hasDerivAt_J j hg x).deriv

theorem contDiff_J (n : ℕ) : ∀ (j : ℕ) (g : ℝ → ℂ), Sm g → ContDiff ℝ n (J j g) := by
  induction n with
  | zero => intro j g hg; exact contDiff_zero.2 (Differentiable.continuous (𝕜 := ℝ) fun x => (hasDerivAt_J j hg x).differentiableAt)
  | succ n ih =>
    intro j g hg
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_J j hg x).differentiableAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · rw [J_deriv j hg]; exact ih _ _ (smooth_deriv₂ hg)

theorem smooth_J (j : ℕ) {g : ℝ → ℂ} (hg : Sm g) : Sm (J j g) := contDiff_infty.2 fun n => contDiff_J n j g hg

theorem iteratedDeriv_J (i : ℕ) : ∀ (j : ℕ) (g : ℝ → ℂ), Sm g → iteratedDeriv i (J j g) = J (j + i) (iteratedDeriv i g) := by
  induction i with
  | zero => intro j g _; simp
  | succ i ih =>
    intro j g hg
    rw [iteratedDeriv_succ', J_deriv j hg, ih _ _ (smooth_deriv₂ hg), iteratedDeriv_succ', show j + 1 + i = j + (i + 1) by ring]

theorem J_bd (j : ℕ) (g : ℝ → ℂ) (A : ℝ) (h : ∀ x : ℝ, |x| ≤ 1 → ‖g x‖ ≤ A) (x : ℝ) (hx : |x| ≤ 1) : ‖J j g x‖ ≤ A := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun t : ℝ => (t : ℂ) ^ j * g (t * x)) (C := A) ?_
  · simpa [J] using this
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have h1 : ‖(t : ℂ) ^ j‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact pow_le_one₀ ht.1.le ht.2
  have h2 : ‖g (t * x)‖ ≤ A := h _ (by
    rw [abs_mul, abs_of_pos ht.1]
    calc t * |x| ≤ 1 * 1 := mul_le_mul ht.2 hx (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _)
  rw [norm_mul]
  calc _ ≤ 1 * A := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = A := one_mul _

theorem J_eq {h : ℝ → ℂ} (hh : Sm h) (x : ℝ) : h x = h 0 + x * J 0 (deriv h) x := by
  have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => h (t * x)) ((x : ℂ) * deriv h (t * x)) t := by
    intro t _
    have e : HasDerivAt (fun t : ℝ => t * x) x t := by simpa using (hasDerivAt_id t).mul_const x
    have e2 : HasDerivAt (fun t : ℝ => h (t * x)) (x • deriv h (t * x)) t := (differentiable_of_smooth hh (t * x)).hasDerivAt.scomp t e
    rwa [Complex.real_smul] at e2
  have hc' : Continuous (deriv h) := (smooth_deriv₂ hh).continuous
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((by fun_prop : Continuous fun t : ℝ => (x : ℂ) * deriv h (t * x)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h2
  simp only [one_mul, zero_mul] at h2
  simp only [J, pow_zero, one_mul]
  rw [h2]; ring

theorem had {h : ℝ → ℂ} (hh : Sm h) : ∃ h₁ : ℝ → ℂ, Sm h₁ ∧ (∀ x : ℝ, h x = h 0 + x * h₁ x) ∧
    ∀ (i : ℕ) (A : ℝ), (∀ x : ℝ, |x| ≤ 1 → ‖iteratedDeriv (i + 1) h x‖ ≤ A) → ∀ x : ℝ, |x| ≤ 1 → ‖iteratedDeriv i h₁ x‖ ≤ A := by
  refine ⟨J 0 (deriv h), smooth_J 0 (smooth_deriv₂ hh), J_eq hh, fun i A hA x hx => ?_⟩
  rw [iteratedDeriv_J i 0 _ (smooth_deriv₂ hh), ← iteratedDeriv_succ']
  exact J_bd _ _ A hA x hx

end GeneralLinearForms.Proofs₂.FourierTransformSmoothAtInfinity
