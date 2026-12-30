import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.ProcyclicSubgroups.ClosureOfPowers

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Polynomial
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem exists_bound_eval_on_unit_ball (P : ℂ_[p][X]) : ∃ C, ∀ t : ℂ_[p], ‖t‖ ≤ 1 → ‖P.eval t‖ ≤ C := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨C, a⟩ := a
    obtain ⟨D, b⟩ := b
    exact ⟨C + D, fun t h => by rw [eval_add]; exact norm_add_le_of_le (a t h) (b t h)⟩
  | monomial n a =>
    refine ⟨‖a‖, fun t h => ?_⟩
    rw [eval_monomial, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

theorem exists_polynomial_apply_pow_succ {c : ℕ} {f : X.F} (h : IsKilledByAugmentationPower ⊤ c f) (x : X.Q) : ∃ P : ℂ_[p][X], ∀ n : ℕ, f (x ^ (n + 1)) = P.eval (n : ℂ_[p]) := by
  have d : ∀ k m : ℕ, (fwdDiff 1)^[k] (fun n : ℕ => f (x ^ (n + 1))) m = IteratedDifference₂ (List.replicate k x) f (x ^ (m + 1)) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k i => intro m; rw [Function.iterate_succ_apply', fwdDiff, i, i, pow_succ' x (m + 1)]; rfl
  refine ⟨∑ k ∈ Finset.range c, C (IteratedDifference₂ (List.replicate k x) f (x ^ (0 + 1)) / k.factorial) * descPochhammer _ k, fun n => ?_⟩
  have e := shift_eq_sum_fwdDiff_iter 1 (fun n : ℕ => f (x ^ (n + 1))) n 0
  simp only [d, smul_eq_mul, mul_one, zero_add n] at e
  rw [e, eval_finsetSum, Finset.sum_subset (s₂ := Finset.range (n + 1 + c)) (by simp),
    ← Finset.sum_subset (s₁ := Finset.range c) (by simp)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div]; ring
  · intro k _ a
    rw [(polynomialOnSubgroup_mono h le_rfl (by simpa using a : c ≤ k)).2 _ (by simp) (by simp)]; simp
  · intro k _ a
    rw [Nat.choose_eq_zero_of_lt (by simpa using a), zero_smul]

theorem exists_apply_mul_pow_sub_eq_linear_add {c : ℕ} {f : X.F} (h : IsKilledByAugmentationPower ⊤ c f) (x : X.Q) : ∃ (a : ℂ_[p]) (R : ℂ_[p][X]), ∀ n : ℕ,
    f (x * x ^ n) - f x = a * n + n ^ 2 * R.eval (n : ℂ_[p]) := by
  obtain ⟨P, e⟩ := exists_polynomial_apply_pow_succ h x
  refine ⟨P.divX.coeff 0, P.divX.divX, fun n => ?_⟩
  have a := congrArg (eval (n : ℂ_[p])) (X_mul_divX_add P)
  have b := congrArg (eval (n : ℂ_[p])) (X_mul_divX_add P.divX)
  have z := e 0
  rw [zero_add, pow_one, Nat.cast_zero, ← coeff_zero_eq_eval_zero] at z
  rw [eval_add, eval_mul, eval_X, eval_C] at a b
  rw [← pow_succ', e, z]
  linear_combination -a - n * b

theorem exists_quadratic_bound_on_nfC {f : X.F} (h : Continuous f) {x : X.Q} {R : ℂ_[p][X]} (e : ∀ n : ℕ, f (x * x ^ n) - f x = n ^ 2 * R.eval (n : ℂ_[p])) :
    ∃ C, ∀ k, ∀ y ∈ nfC x k, ‖f (x * y) - f x‖ ≤ (‖(p : ℂ_[p])‖ ^ k) ^ 2 * C := by
  obtain ⟨C, b⟩ := exists_bound_eval_on_unit_ball R
  refine ⟨C, fun k y m => nf_nat (T := {y | ‖f (x * y) - f x‖ ≤ (‖(p : ℂ_[p])‖ ^ k) ^ 2 * C})
    (isClosed_le ((h.comp (continuous_const_mul x)).sub continuous_const).norm continuous_const) (fun t => ?_) m⟩
  show ‖_‖ ≤ _
  rw [← pow_mul, e, norm_mul, norm_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (b _ (IsUltrametricDist.norm_natCast_le_one _ _)) (norm_nonneg _) (by positivity)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)

theorem tendsto_difference_quotient_pow_mul_lg (an : LogarithmConvergenceBounds) (u : X.E) {f : X.F} (h : f ∈ evS X) (q : X.Q) (r : ℕ) :
    Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ ((u ^ r) ^ p ^ k) q) - f q)) atTop (nhds (r * ActionLogarithm u f q)) := by
  induction r with
  | zero => simp
  | succ r i =>
    have l := tendsto_action_pow_prime_pow an (u ^ r) ((evOp_logarithm an u).mem h) q
    obtain ⟨_, δ, a, b⟩ := h
    obtain ⟨_, _, _, d⟩ := (an p X).1 δ a
    have t := Metric.tendstoUniformly_iff.1 (d u _ f b).2
    have s : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (u ^ p ^ k) (X.κ ((u ^ r) ^ p ^ k) q)) - f (X.κ ((u ^ r) ^ p ^ k) q))) atTop (nhds (ActionLogarithm u f q)) :=
      l.congr_dist (Metric.tendsto_nhds.2 fun ε o => (t ε o).mono fun k w => by rw [Real.dist_0_eq_abs, abs_dist]; exact w _)
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (i.add s).congr fun k => ?_
    rw [← MulAut.mul_apply, ← map_mul, ← pow_mul, ← pow_mul, ← pow_add, show p ^ k + r * p ^ k = (r + 1) * p ^ k by ring]
    ring

end ProPGrothendieck.SurfaceGroupOuterActions
