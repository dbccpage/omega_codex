import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Topology Filter Polynomial Asymptotics Bornology
theorem exists_polynomial_of_entire_isBigO_pow (n : ℕ) : ∀ f : ℂ → ℂ, Differentiable ℂ f → f =O[cobounded ℂ] (· ^ n) → ∃ p : ℂ[X], ∀ u, f u = p.eval u := n.rec
  (fun f d o => (d.exists_const_forall_eq_of_bounded (d.continuous.isBounded_range_iff_isBigO.2 (Metric.cobounded_eq_cocompact (α := ℂ) ▸ o.trans (.of_bound 1 (by simp))))).elim fun c e => ⟨C c, by simpa⟩) fun n i f d o => by
    have z : ∀ᶠ u : ℂ in cobounded ℂ, 1 ≤ ‖u‖ := eventually_cobounded_le_norm 1
    obtain ⟨p, e⟩ := i (dslope f 0) (differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 d.differentiableOn)) (((isBigO_refl (·⁻¹) _).mul (o.sub (.of_bound (f := fun _ => f 0) ‖f 0‖ (z.mono fun u m =>
      le_mul_of_one_le_right (norm_nonneg _) (norm_pow u _ ▸ one_le_pow₀ m))))).congr' (z.mono fun u m => by rw [dslope_of_ne _ (norm_pos_iff.1 (one_pos.trans_le m)), slope_def_module]; simp)
        (z.mono fun u m => by have := norm_pos_iff.1 (one_pos.trans_le m); field_simp; exact pow_succ' u n))
    exact ⟨X * p + C (f 0), fun u => by simpa [← e, eq_sub_iff_add_eq, eq_comm] using sub_smul_dslope f 0 u⟩
variable {ψ : ℂ → ℂ} {q : ℂ[X][X]}
theorem continuous_evalEval_comp (c : Continuous ψ) (q : ℂ[X][X]) : Continuous fun u => q.evalEval u (ψ u) := q.induction_on' (fun _ _ a b => by simpa only [evalEval_add] using a.fun_add b) fun n a => by
  simpa [evalEval] using a.continuous.fun_mul (c.fun_pow n)
theorem norm_root_le_sum_coeff_add_one₂ (m : q.Monic) {u y : ℂ} (e : q.evalEval u y = 0) : ‖y‖ ≤ ∑ i ∈ Finset.range q.natDegree, ‖(q.coeff i).eval u‖ + 1 := by
  have := (IsRoot.norm_lt_cauchyBound (m.map (evalRingHom u)).ne_zero ((map_evalRingHom_eval ..).trans e)).le
  rw [cauchyBound, (m.map _).leadingCoeff, m.natDegree_map, nnnorm_one, div_one] at this
  simpa [← NNReal.coe_le_coe] using this.trans (add_le_add (Finset.sup_le fun i o => Finset.single_le_sum (f := fun i => ‖(q.map (evalRingHom u)).coeff i‖₊) (fun _ _ => zero_le) o) le_rfl)
theorem exists_polynomial_of_continuous_root (c : Continuous ψ) (m : q.Monic) {s : Set ℂ} (n : s.Countable) (e : ∀ u ∉ s, q.evalEval u (ψ u) = 0 ∧ q.derivative.evalEval u (ψ u) ≠ 0) : ∃ p : ℂ[X], q.eval p = 0 ∧ ∀ u, ψ u = p.eval u := by
  have z := congrFun ((continuous_evalEval_comp c q).ext_on (n.dense_compl ℝ) continuous_const fun u o => (e u o).1)
  refine (exists_polynomial_of_entire_isBigO_pow ((Finset.range q.natDegree).sup fun i => (q.coeff i).natDegree) ψ (fun u => (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable n c.continuousOn (fun v o => ?_) one_pos).analyticAt.differentiableAt) ?_).imp fun p h =>
    ⟨funext fun u => by simpa [h, evalEval, eval_eq_sum_range (p := q), eval_finsetSum] using z u, h⟩
  · obtain ⟨A, a⟩ := X_sub_C_dvd_sub_C_eval (a := C (ψ v)) (p := q)
    obtain ⟨r, b⟩ := dvd_iff_isRoot.2 (z v)
    have a0 : A.evalEval v (ψ v) ≠ 0 := fun w => (e v o.2).2 (by simpa [evalEval_add, evalEval_mul, evalEval_sub, w] using congrArg (·.derivative.evalEval v (ψ v)) a)
    refine (hasDerivAt_iff_tendsto_slope.2 (((r.continuous.fun_neg.continuousAt.div (continuous_evalEval_comp c A).continuousAt a0).mono_left nhdsWithin_le_nhds).congr' ?_)).differentiableAt
    filter_upwards [nhdsWithin_le_nhds ((continuous_evalEval_comp c A).continuousAt.eventually_ne a0), self_mem_nhdsWithin] with u w w'
    have := congrArg (evalEval u (ψ u)) a
    simp only [b, evalEval_sub, evalEval_mul, evalEval_C, evalEval_X, z, eval_mul, eval_sub, eval_C, eval_X] at this
    rw [slope_def_field]
    exact (div_eq_div_iff w (sub_ne_zero.2 w')).2 (by linear_combination this)
  have b (p : ℂ[X]) {n} (o : p.natDegree ≤ n) : (p.eval ·) =O[cobounded ℂ] (· ^ n) := by simpa using isBigO_cobounded_of_degree_le (P := p) (Q := X ^ n) (by simpa using degree_le_of_natDegree_le o)
  exact (IsBigO.of_norm_le fun u => norm_root_le_sum_coeff_add_one₂ m (z u)).trans ((IsBigO.fun_sum fun i o => (b _ (Finset.le_sup (f := fun i => (q.coeff i).natDegree) o)).norm_left).add (by simpa using (b 1 (by simp)).norm_left))
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
