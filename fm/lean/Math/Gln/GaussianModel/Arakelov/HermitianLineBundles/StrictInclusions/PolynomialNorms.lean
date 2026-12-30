import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.HypersurfacePolydisc
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Polynomial.Fourier

noncomputable section
namespace Arakelov.Analysis
open MvPolynomial Filter Finset Real Topology
variable {σ M : Type} [AddCommGroup M] [Module ℂ M] {r r' : ℝ}

theorem sum_eq_of_subset {f : MvPolynomial σ ℂ} {s} (h : f.support ⊆ s) (w : _ → ℝ) : ∑ m ∈ f.support, ‖f.coeff m‖ * w m = ∑ m ∈ s, ‖f.coeff m‖ * w m :=
  sum_subset h (by simp +contextual)

def total (r : ℝ) : Seminorm ℂ (MvPolynomial σ ℂ) := .of (fun f => ∑ m ∈ f.support, ‖f.coeff m‖ * |r| ^ m.degree)
  (fun f g => by
    classical
    rw [sum_eq_of_subset support_add, sum_eq_of_subset (subset_union_left (s₂ := g.support)), sum_eq_of_subset (f := g) (subset_union_right (s₁ := f.support)), ← sum_add_distrib]
    exact sum_le_sum fun m _ => by rw [← add_mul]; gcongr; exact norm_add_le ..)
  fun a f => by rw [sum_eq_of_subset support_smul]; simp [mul_sum, mul_assoc]

theorem total_apply (p : 0 ≤ r) (f : MvPolynomial σ ℂ) : total r f = ∑ m ∈ f.support, ‖f.coeff m‖ * r ^ m.degree := by
  conv_rhs => rw [← abs_of_nonneg p]
  rfl

theorem total_monomial (p : 0 ≤ r) (m : σ →₀ ℕ) (c : ℂ) : total r (monomial m c) = ‖c‖ * r ^ m.degree := by
  classical
  rw [total_apply p, sum_eq_of_subset support_monomial_subset]; simp

theorem map_sum_le {κ : Type} (p : Seminorm ℂ M) (s : Finset κ) (f : κ → M) : p (∑ k ∈ s, f k) ≤ ∑ k ∈ s, p (f k) :=
  le_sum_of_subadditive p (by simp) (map_add_le_add p) s f

theorem le_total (pos : 0 ≤ r) (p : Seminorm ℂ (MvPolynomial σ ℂ)) {C} (h : ∀ m, p (monomial m 1) ≤ C * r ^ m.degree) (f) : p f ≤ C * total r f := by
  nth_rw 1 [f.as_sum]
  grw [map_sum_le, total_apply pos, mul_sum]
  exact sum_le_sum fun m _ => by grw [mul_left_comm, ← h, ← map_smul_eq_mul]; simp [smul_monomial]

theorem total_le_pow (l : 1 ≤ r) {f : MvPolynomial σ ℂ} {n} (h : ∀ m ∈ f.support, m.degree ≤ n) : total r f ≤ r ^ n * total 1 f := by
  rw [total_apply (by linarith), total_apply zero_le_one, mul_sum]
  exact sum_le_sum fun m k => by grw [h m k]; simp [mul_comm]

theorem coeff_le [Finite σ] {f : MvPolynomial σ ℂ} {S} (h : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z f‖ ≤ S) (m) : ‖f.coeff m‖ ≤ S := by
  suffices ∀ n (f : MvPolynomial (Fin n) ℂ), (∀ z : _ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z f‖ ≤ S) → ∀ m, ‖f.coeff m‖ ≤ S by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
    rw [← coeff_rename_mapDomain e e.injective]
    exact this _ _ (fun z k => by rw [eval_rename]; exact h _ fun _ => k _) _
  intro n f h m
  induction n with
  | zero => obtain ⟨c, rfl⟩ := C_surjective _ f; simpa [Subsingleton.elim m 0] using h 1
  | succ n ih =>
    rw [← m.cons_tail, ← finSuccEquiv_coeff_coeff]
    refine ih _ (fun z one => ?_) _
    rw [← Polynomial.coeff_map]
    have b x (k : ‖x‖ = 1) := eval_eq_eval_mv_eval' z x f ▸ h (Fin.cons x z) (Fin.cases k one)
    generalize (finSuccEquiv ℂ n f).map (eval z) = P at *
    have S0 := (norm_nonneg _).trans (b 1 norm_one)
    by_cases k : m 0 ∈ P.support
    · refine le_of_sq_le_sq ((single_le_sum (f := (‖P.coeff ·‖ ^ 2)) (fun _ _ => sq_nonneg _) k).trans ?_) S0
      rw [P.sum_sq_norm_coeff_eq_circleAverage]
      exact circleAverage_mono_on_of_le_circle (Continuous.continuousOn (by fun_prop)).circleIntegrable' fun x k => by grw [b x (by simpa using k)]
    · simp_all

theorem exists_total_le [Finite σ] (p : 0 < r) (l : r < r') :
    ∃ C ≥ 0, ∀ (f : MvPolynomial σ ℂ) S, (∀ z : σ → ℂ, (∀ i, ‖z i‖ ≤ r') → ‖eval z f‖ ≤ S) → total r f ≤ C * S := by
  classical
  have := Fintype.ofFinite σ
  have p' := p.trans l
  refine ⟨∏ _ : σ, ∑' n : ℕ, (r / r') ^ n, by positivity, fun f S h => ?_⟩
  have S0 := (norm_nonneg _).trans (h 0 (by simp [p'.le]))
  have b m (k : m ∈ f.support) : ‖f.coeff m‖ * r ^ m.degree ≤ (∏ i, (r / r') ^ m i) * S := by
    grw [← coeff_le (S := S) (f := ∑ m ∈ f.support, monomial m (f.coeff m * ∏ i, (r' : ℂ) ^ m i)) (fun z one => ?_) m]
    · simp only [coeff_sum, coeff_monomial, sum_ite_eq', k, ite_true, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
      simp [abs_of_pos p', div_pow]; field_simp; rfl
    · convert h (r' * z ·) (by simp [one, abs_of_pos p']) using 2
      rw [eval_eq' _ f]; simp [eval_monomial, mul_pow, prod_mul_distrib, mul_assoc]
  grw [total_apply p.le, sum_le_sum b, ← sum_mul]
  gcongr 1
  calc _ = ∑ m ∈ f.support.image (⇑), ∏ i, (r / r') ^ m i := by rw [sum_image DFunLike.coe_injective.injOn]
    _ ≤ ∑ m ∈ Fintype.piFinset fun i => f.support.image (· i), ∏ i, (r / r') ^ m i :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun m k => Fintype.mem_piFinset.2 fun _ => mem_image_of_mem _ k) (by intros; positivity)
    _ ≤ _ := by
      rw [← prod_univ_sum]; gcongr
      exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one p').2 l)).sum_le_tsum _ (by intros; positivity)

theorem eval_le_total (p : 0 ≤ r) {z : σ → ℂ} (h : ∀ i, ‖z i‖ ≤ r) (f) : ‖eval z f‖ ≤ total r f := by
  grw [eval_eq, norm_sum_le, total_apply p]
  simp only [norm_mul, norm_prod, norm_pow, Finsupp.degree_apply, ← prod_pow_eq_pow_sum]
  gcongr; exact h _

theorem exists_total_le_mul [Finite σ] {δ : MvPolynomial σ ℂ} (h : δ ≠ 0) (p : 0 < r) (l : r < r') : ∃ C ≥ 0, ∀ f, total r f ≤ C * total r' (δ * f) := by
  have := Fintype.ofFinite σ
  obtain ⟨ρ, l, l'⟩ := exists_between l
  obtain ⟨C, C0, hC⟩ := exists_total_le (σ := σ) p l
  suffices ∀ᶠ K in atTop, ∀ z ∈ Metric.closedBall 0 ρ, ∀ f, ‖eval z f‖ ≤ K * total r' (δ * f) by
    obtain ⟨K, h, K0⟩ := (this.and (eventually_ge_atTop 0)).exists
    exact ⟨C * K, by positivity, fun f => (hC f _ fun z k => h z (by simpa [pi_norm_le_iff_of_nonneg (p.trans l).le]) f).trans_eq (mul_assoc ..).symm⟩
  refine (isCompact_closedBall 0 ρ).induction_on (p := fun s => ∀ᶠ K in atTop, ∀ z ∈ s, ∀ f, ‖eval z f‖ ≤ K * total r' (δ * f)) (by simp)
    (fun _ _ l h => h.mono fun _ h z m => h z (l m)) (fun _ _ a b => (a.and b).mono fun _ h z m => m.elim (h.1 z) (h.2 z)) fun z m => ?_
  obtain ⟨w, n⟩ : ∃ w, eval w δ ≠ 0 := by by_contra! k; exact h (MvPolynomial.funext (by simpa))
  have an : AnalyticOnNhd ℂ (fun t : ℂ => eval (z + t • (w - z)) δ) .univ := fun _ _ => (AnalyticOnNhd.eval_mvPolynomial δ _ trivial).comp (by fun_prop)
  have iso := (an 0 trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
    n (by simpa using an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial e (x := 1) trivial)
  have inside : ∀ᶠ t : ℂ in 𝓝 0, ‖z + t • (w - z)‖ < r' := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp at m ⊢; linarith)
  obtain ⟨η, η0, hη⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_closedBall _).eventually_iff.1 (iso.and (nhdsWithin_le_nhds inside))
  have cont := MvPolynomial.continuous_eval δ
  have : ∀ᶠ x : ℝ × (σ → ℂ) in 𝓝 (0, z), ∀ t ∈ Metric.sphere (0 : ℂ) η, x.1 < ‖eval (x.2 + t • (w - z)) δ‖ ∧ ‖x.2 + t • (w - z)‖ < r' :=
    (isCompact_sphere ..).eventually_forall_of_forall_eventually fun t k => have h := hη ⟨k.le, Metric.ne_of_mem_sphere k η0.ne'⟩
      .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (norm_pos_iff.2 h.1)) (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h.2)
  obtain ⟨a, ha, U, hU, good⟩ := mem_nhds_prod_iff.1 this
  refine ⟨U, nhdsWithin_le_nhds hU, ?_⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually ha, eventually_gt_atTop 0] with K k K0 y u f
  have d : Differentiable ℂ fun t : ℂ => eval (y + t • (w - z)) f := fun _ => ((AnalyticOnNhd.eval_mvPolynomial f _ trivial).comp (by fun_prop)).differentiableAt
  simpa using Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 η) (C := K * total r' (δ * f)) Metric.isBounded_ball d.diffContOnCl (fun t m => by
    have := @good (K⁻¹, y) ⟨k, u⟩ t (Metric.frontier_ball_subset_sphere m)
    grw [← eval_le_total (by linarith) fun i => (norm_le_pi_norm _ i).trans this.2.le, map_mul, norm_mul, ← this.1]
    simp [K0.ne']) (subset_closure (Metric.mem_ball_self η0))

end Arakelov.Analysis
