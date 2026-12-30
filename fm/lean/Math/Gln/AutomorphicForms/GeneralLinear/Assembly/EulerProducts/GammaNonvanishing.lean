import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Filter Complex Topology

namespace GeneralLinearForms.LanglandsGroupStatements

theorem nz_prod {ι : Type} {U : Set ℂ} (e : Multiset ι) (g : ι → ℂ → ℂ) (h : ∀ x ∈ e, DifferentiableOn ℂ (g x) U) :
    DifferentiableOn ℂ (fun s => (e.map fun x => g x s).prod) U := by
  induction e using Multiset.induction_on with
  | empty => simp
  | cons x e ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h x (Multiset.mem_cons_self _ _)).mul (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

theorem nz_fac (e : Multiset (Nat.Primes × ℂ)) (U : Set ℂ) : DifferentiableOn ℂ (fac e) U :=
  nz_prod e (fun x s => 1 - x.2 * ((x.1 : ℕ) : ℂ) ^ (-s)) fun x _ =>
    ((differentiable_const _).sub ((differentiable_id.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.2 x.1.2.ne_zero))).const_mul _)).differentiableOn

theorem nz_fac_ne (e : Multiset (Nat.Primes × ℂ)) (h : ∀ x ∈ e, ‖x.2‖ ≤ 1) (s : ℂ) (hs : 0 < s.re) : fac e s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, hx, h1⟩ := Multiset.mem_map.1 h0
  have hp : ‖((x.1 : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos x.1.2.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast x.1.2.one_lt) (by simpa using hs)
  have h2 := congrArg norm (sub_eq_zero.1 h1)
  rw [norm_one, norm_mul] at h2
  nlinarith [h x hx, norm_nonneg x.2, norm_nonneg (((x.1 : ℕ) : ℂ) ^ (-s))]

theorem nz_gam (m : ℂ) (hm : 0 ≤ m.re) : DifferentiableOn ℂ (fun s => Gammaℝ (s + m)) {s | 0 < s.re} := by
  have h : DifferentiableOn ℂ (fun s => ((Gammaℝ (s + m))⁻¹)⁻¹) {s | 0 < s.re} :=
    (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const m)).differentiableOn.inv fun s hs =>
      inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; exact add_pos_of_pos_of_nonneg hs hm))
  simpa using h

theorem s_nz : St_nz := by
  rintro μ L H u hμ ⟨N, D, T, Q, η, Ξ, hle, hQ, hΞ, hz, -, he⟩ hH hL s h0 h1 hs
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hne : ∀ z : ℂ, z.re ≠ 1 → z - 1 - u * I ≠ 0 := fun z hz h => hz (by
    have := congrArg re h
    simp at this
    linarith)
  have hF : DifferentiableOn ℂ (fun s => Ξ s * fac D s * (s - 1 - u * I)) {s | 0 < s.re} :=
    (hΞ.differentiableOn.mul (nz_fac D _)).mul (by fun_prop)
  have hG : DifferentiableOn ℂ (fun s => (T.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod * (Q : ℂ) ^ s *
      (μ.map fun m => Gammaℝ (s + m)).prod * fac N s * H s) {s | 0 < s.re} := by
    refine ((((nz_prod T (fun τ s => (s - τ * I) * (s - τ * I - 1)) fun τ _ => by fun_prop).mul ?_).mul
      (nz_prod μ (fun m s => Gammaℝ (s + m)) fun m hm => nz_gam m ?_)).mul (nz_fac N _)).mul hH
    · exact (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.2 hQ.ne'))).differentiableOn
    · obtain ⟨j, hj⟩ := hμ m hm
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      linarith
  have key := (hF.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 3) (by simp) (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show (2 : ℝ) < (3 : ℂ).re by simp; norm_num)] with z hz
      have h2 : 2 < z.re := hz
      rw [he z (by linarith), hL z h2, mul_assoc _ (H z / _), div_mul_cancel₀ _ (hne z (by linarith))]) h0
  simp only [hs, mul_zero] at key
  exact mul_ne_zero (mul_ne_zero (fun h => h1.ne (hz s h)) (nz_fac_ne D (fun x hx => hle x (Multiset.mem_add.2 (Or.inr hx))) s h0))
    (hne s (by linarith)) key

end GeneralLinearForms.LanglandsGroupStatements
