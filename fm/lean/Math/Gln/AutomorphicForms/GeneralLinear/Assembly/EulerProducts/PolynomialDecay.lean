import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Filter Polynomial Topology

namespace GeneralLinearForms.LanglandsGroupStatements

theorem poly_eq_zero_of_tendsto (q : ℂ[X]) (h : Tendsto (fun x : ℝ => q.eval (x : ℂ)) atTop (𝓝 0)) : q = 0 := by
  by_cases hd : 0 < q.degree
  · have hx : Tendsto (fun x : ℝ => ‖(x : ℂ)‖) atTop atTop := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
    exact absurd (q.tendsto_norm_atTop hd hx) (not_tendsto_atTop_of_tendsto_nhds h.norm)
  · rw [eq_C_of_degree_le_zero (not_lt.1 hd)] at h ⊢
    simp only [eval_C] at h
    rw [tendsto_nhds_unique tendsto_const_nhds h, map_zero]

theorem poly_tendsto_mul {e : ℝ → ℂ} (he : ∀ j : ℕ, Tendsto (fun x : ℝ => (x : ℂ) ^ j * e x) atTop (𝓝 0)) (p : ℂ[X]) :
    Tendsto (fun x : ℝ => p.eval (x : ℂ) * e x) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, add_mul, add_zero] using hp.add hq
  | monomial n a => simpa only [eval_monomial, mul_assoc, mul_zero] using (he n).const_mul a

theorem s_poly : St_poly := by
  rintro g r r' K ⟨c, hc, hg⟩ h
  have ev : ∀ (t : Multiset ℂ) (s : ℂ), ((t.map fun z => X - C z).prod).eval s = (t.map fun z => s - z).prod := fun t s => by
    simp [eval_multiset_prod, Multiset.map_map]
  have h0 : C K * (r'.map fun z => X - C z).prod - C c * (r.map fun z => X - C z).prod = 0 := by
    refine poly_eq_zero_of_tendsto _ ((poly_tendsto_mul hg (r.map fun z => X - C z).prod).congr' (h.mono fun x hx => ?_))
    simp only [eval_sub, eval_mul, eval_C, ev, ← hx]
    ring
  rw [sub_eq_zero] at h0
  have hK : K ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at h0
    exact mul_ne_zero (C_ne_zero.2 hc) (monic_multisetProd_X_sub_C r).ne_zero h0.symm
  have := congrArg roots h0
  rw [roots_C_mul _ hK, roots_C_mul _ hc, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  exact this.symm

end GeneralLinearForms.LanglandsGroupStatements
