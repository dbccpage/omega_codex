import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Complex
open scoped ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements

theorem prod_diff {ι : Type} (m : Multiset ι) (f : ι → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun s => (m.map fun i => f i s).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (hf a).mul ih

theorem fac_diff (e : Multiset (Nat.Primes × ℂ)) : Differentiable ℂ (fac e) :=
  prod_diff e (fun x s => 1 - x.2 * ((x.1 : ℕ) : ℂ) ^ (-s)) fun x =>
    ((differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 x.1.2.ne_zero))).const_mul _).const_sub _

theorem fac_ne_of_one_lt {e : Multiset (Nat.Primes × ℂ)} (he : ∀ x ∈ e, ‖x.2‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) : fac e s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
  have h1 : ‖((x.1 : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos x.1.2.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast x.1.2.one_lt) (by simp; linarith)
  have h2 : ‖x.2 * ((x.1 : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (he x hx) (norm_nonneg _) h1
  rw [← sub_eq_zero.1 h0] at h2
  simp at h2

theorem gamma_two (μ : Multiset ℂ) (s : ℂ) (h : ∀ m ∈ μ, s + m ≠ 0) :
    (μ.map fun m => Gammaℝ (s + 2 + m)).prod = (2 * Real.pi : ℂ)⁻¹ ^ μ.card * (μ.map (s + ·)).prod * (μ.map fun m => Gammaℝ (s + m)).prod := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    have e : s + 2 + a = s + a + 2 := by ring
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [ih fun m hm => h m (Multiset.mem_cons_of_mem hm), e, Gammaℝ_add_two (h a (Multiset.mem_cons_self _ _))]
    ring

theorem s_step : St_step := by
  rintro μ H hμ ⟨N, D, T, Q, η, Ξ, hle, hQ, hΞ, hz, hfe, hE⟩
  have hQ' : (Q : ℂ) ≠ 0 := ofReal_ne_zero.2 hQ.ne'
  have hD : ∀ s : ℂ, 1 < s.re → Ξ s * fac D s ≠ 0 := fun s hs =>
    mul_ne_zero (fun h => by have := hz s h; linarith) (fac_ne_of_one_lt (fun x hx => hle x (Multiset.mem_add.2 (Or.inr hx))) hs)
  refine ⟨Ξ, fun s => (T.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod, N, D, (Q : ℂ) ^ 2 * (2 * Real.pi : ℂ)⁻¹ ^ μ.card,
    ⟨hΞ, prod_diff T _ fun τ => by fun_prop, fac_diff N, fac_diff D, (prod_diff μ (fun m s => s + m) fun m => by fun_prop).const_mul _⟩,
    ⟨⟨η, hfe⟩, fun s => ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · simp only [st, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun τ _ => ?_
    simp
    ring
  · have h := hD s hs
    have h' := h
    rw [hE s hs] at h'
    simp only [mul_ne_zero_iff] at h h'
    exact ⟨h.1, h'.1.1.1.1, h'.2⟩
  · have hs2 : 1 < (s + 2).re := by simp; linarith
    have hm : ∀ m ∈ μ, s + m ≠ 0 := fun m hm h0 => by
      obtain ⟨j, hj⟩ := hμ m hm
      have h1 := congrArg re h0
      have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
      simp at h1
      linarith
    rw [hE s hs, hE _ hs2, gamma_two μ s hm, cpow_add _ _ hQ', cpow_ofNat]
    ring

end GeneralLinearForms.LanglandsGroupStatements
