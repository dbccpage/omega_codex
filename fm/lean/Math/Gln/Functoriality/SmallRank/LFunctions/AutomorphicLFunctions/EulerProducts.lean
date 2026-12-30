import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
open Filter Topology Complex
noncomputable section
namespace AutomorphicRepresentationsGL.EulerProductAnalysis
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison
variable {W : AutomorphicData} {K : TotallyRealSubfield}
abbrev H1 : Set ℂ := {s | 1 < s.re}
theorem H1_open : IsOpen H1 := isOpen_lt continuous_const continuous_re
def EulerProductFunction (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (S : Finset (Pl K)) (s : ℂ) : ℂ := cexp (∑' x, term c S s x)
theorem eulerProduct_eulerProductFunction {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s} (h : Summable (term c S s)) : HasPartialEulerProduct c S s (EulerProductFunction c S s) :=
  ⟨_, h.hasSum, rfl⟩
theorem norm_term (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (S s x) :
    ‖term c S s x‖ = ‖c x.1.1 (x.2 + 1)‖ * (qv x.1.1 : ℝ) ^ (-((x.2 + 1 : ℝ) * s.re)) / (x.2 + 1) := by
  have := two_le_qv₂ x.1.1
  rw [term, norm_div, norm_mul, norm_natCast_cpow_of_pos (by omega)]
  congr 1
  · simp
  · exact_mod_cast norm_natCast (x.2 + 1)
theorem differentiableOn_eulerProductFunction {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S} (h : ∀ s : ℂ, 1 < s.re → Summable (term c S s)) :
    DifferentiableOn ℂ (EulerProductFunction c S) H1 := fun s hs => by
  obtain ⟨x, h1, h2⟩ := exists_between (show 1 < s.re from hs)
  have o : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const continuous_re
  have := differentiableOn_tsum_of_summable_norm (h x h1).norm (U := {s : ℂ | x < s.re})
    (F := fun i s => term c S s i) (fun i => Differentiable.differentiableOn (by
      unfold term
      exact (((differentiable_id.const_mul _).neg.const_cpow (.inl (residueCard_cast_ne_zero₇ _))).const_mul _).div_const _)) o
    fun i w hw => by
      have q : (1 : ℝ) ≤ qv i.1.1 := by have := two_le_qv₂ i.1.1; exact_mod_cast (by omega)
      rw [norm_term, norm_term, ofReal_re]
      have hw : x ≤ w.re := le_of_lt hw
      gcongr
  exact (this.differentiableAt (o.mem_nhds h2)).cexp.differentiableWithinAt
theorem ext_H1 {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f H1) (hg : DifferentiableOn ℂ g H1) (x₀ : ℝ)
    (h : ∀ s : ℂ, 1 < s.re → x₀ < s.re → f s = g s) : ∀ s : ℂ, 1 < s.re → f s = g s := by
  have m : max 1 x₀ < (((max 1 x₀ + 1 : ℝ) : ℂ)).re := by simp
  exact (hf.analyticOnNhd H1_open).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd H1_open)
    (convex_halfSpace_re_gt 1).isPreconnected ((le_max_left _ _).trans_lt m)
    (((isOpen_lt continuous_const continuous_re).mem_nhds m : {s : ℂ | max 1 x₀ < s.re} ∈ _) |>
      fun e => mem_of_superset e fun s hs => h s ((le_max_left _ _).trans_lt hs) ((le_max_right _ _).trans_lt hs))
variable (lf : LocalFacts W) (sh : LocalFactorShape W)
include lf sh
theorem parameterLFactorInv_ne_zero_of_abs_lt_re (v : Pl K) (φ : (W.loc K v).Par) {s : ℂ} (h : ∀ a ∈ φ, |a.2| < s.re) : ParameterLFactorInv φ s ≠ 0 := by
  rcases v with v | w
  · exact parameterLFactorInv_ne_zero sh v φ h
  · obtain ⟨M, -, h1, h2⟩ := exists_parameterLFactorInv_eq_prod_gammaReal lf w φ _ h
    rw [h2]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨μ, hμ, e⟩ := Multiset.mem_map.1 h0
    exact inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simpa using h1 μ hμ)) e
omit sh in
theorem diff_S (θ : W.Fam K) (S : Finset (Pl K)) : Differentiable ℂ fun s => ∏ v ∈ S, ParameterLFactorInv (θ v) s :=
  Differentiable.fun_finsetProd fun v _ => ((lf.laws K v).diff_L _).1
theorem lam_of {θ : W.Fam K} (hb : ∀ v, ∀ a ∈ θ v, |a.2| < 1) {S : Finset (Pl K)} (h1 : ∀ w, .inr w ∈ S)
    (u : ∀ v, Sum.inl v ∉ S → Unr (θ (.inl v))) (hs : ∀ s : ℂ, 1 < s.re → Summable (term (tr θ) S s))
    {f Q : ℂ → ℂ} (hf : Differentiable ℂ f) (hQ : Differentiable ℂ Q) {x₀ : ℝ}
    (h : ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => (ParameterLFactorInv (θ (.inl v)) s)⁻¹) a ∧
      f s * ∏ w, ParameterLFactorInv (θ (.inr w)) s = Q s * a) :
    ∀ s : ℂ, 1 < s.re → f s * ∏ v ∈ S, ParameterLFactorInv (θ v) s = Q s * EulerProductFunction (tr θ) S s := by
  refine ext_H1 (hf.mul (diff_S lf θ S)).differentiableOn (hQ.differentiableOn.mul (differentiableOn_eulerProductFunction hs)) x₀
    fun s s1 s2 => ?_
  obtain ⟨a, a1, a2⟩ := h s s2
  have hb' : ∀ v, ∀ a ∈ θ v, |a.2| < s.re := fun v a ha => (hb v a ha).trans s1
  have p := eul_prod lf sh u hb' (hs s s1).hasSum
  have := ((S.toLeft.hasProd fun v => (ParameterLFactorInv (θ (.inl v)) s)⁻¹).mul_isCompl (t := {v | Sum.inl v ∉ S})
    (by rw [← eq_compl_iff_isCompl, eq_comm, compl_eq_comm]; ext v; simp) p).unique a1
  have e : S.toRight = Finset.univ := Finset.eq_univ_of_forall fun w => by simpa using h1 w
  have n : ∏ v ∈ S.toLeft, ParameterLFactorInv (θ (.inl v)) s ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => parameterLFactorInv_ne_zero sh v _ (hb' _)
  conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.prod_disjSum, e]
  rw [mul_left_comm, a2, ← this, Finset.prod_inv_distrib, EulerProductFunction]
  field_simp
omit lf sh
theorem mero_div {N Q : ℂ → ℂ} (hN : Differentiable ℂ N) (hQ : Differentiable ℂ Q) (x) :
    MeromorphicAt (fun s => N s / Q s) x := (hN.analyticAt x).meromorphicAt.div (hQ.analyticAt x).meromorphicAt
theorem lower {N Q : ℂ → ℂ} (hN : Differentiable ℂ N) (hQ : Differentiable ℂ Q) (h0 : ∃ s, Q s ≠ 0) {w}
    (hw : N w ≠ 0) : ∃ c > 0, ∀ᶠ s in 𝓝[≠] w, c ≤ ‖N s / Q s‖ := by
  have p := norm_pos_iff.2 hw
  refine ⟨‖N w‖ / 2 / (‖Q w‖ + 1), by positivity, ?_⟩
  filter_upwards [holdsCodiscretely_ne_zero_of_differentiable hQ h0 w,
    nhdsWithin_le_nhds ((hN.continuous.norm.tendsto w).eventually (lt_mem_nhds (half_lt_self p))),
    nhdsWithin_le_nhds ((hQ.continuous.norm.tendsto w).eventually (gt_mem_nhds (lt_add_one _)))] with s a b c
  rw [norm_div]
  exact div_le_div₀ (norm_nonneg _) b.le (norm_pos_iff.2 a) c.le
theorem ord_le {L : ℂ → ℂ} {w} (h : ∃ c > 0, ∀ᶠ s in 𝓝[≠] w, c ≤ ‖L s‖) : meromorphicOrderAt L w ≤ 0 := by
  obtain ⟨c, c0, h⟩ := h
  by_contra n
  have := (tendsto_zero_of_meromorphicOrderAt_pos (not_le.1 n)).norm
  rw [norm_zero] at this
  obtain ⟨s, a, b⟩ := (h.and (this.eventually (gt_mem_nhds c0))).exists
  exact a.not_gt b
theorem ord_nonneg {N Q : ℂ → ℂ} (hN : Differentiable ℂ N) (hQ : Differentiable ℂ Q) {w} (h : Q w ≠ 0) :
    0 ≤ meromorphicOrderAt (fun s => N s / Q s) w :=
  ((hN.analyticAt w).div (hQ.analyticAt w) h).meromorphicOrderAt_nonneg
theorem ord_zero {N : ℂ → ℂ} (hN : Differentiable ℂ N) (h : N 0 = 0) :
    0 ≤ meromorphicOrderAt (fun s => N s / (s * (s - 1))) 0 := by
  have d : Differentiable ℂ (dslope N 0) := differentiableOn_univ.1
    ((differentiableOn_dslope (c := 0) univ_mem).2 hN.differentiableOn)
  rw [meromorphicOrderAt_congr (f₂ := fun s => dslope N 0 s / (s - 1))]
  · exact ord_nonneg d (by fun_prop) (by simp)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [dslope_of_ne _ hs, slope_def_field, h, div_div]; simp
theorem ord_one {N : ℂ → ℂ} (hN : Differentiable ℂ N) (h : N 1 ≠ 0) :
    meromorphicOrderAt (fun s => N s / (s * (s - 1))) 1 < 0 := by
  rw [(meromorphicOrderAt_eq_int_iff (n := -1) (mero_div hN (by fun_prop) 1)).2
    ⟨fun s => N s / s, (hN.analyticAt 1).div analyticAt_id one_ne_zero, by simpa using h,
      .of_forall fun s => by simp [div_eq_mul_inv]; ring⟩]
  exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
end AutomorphicRepresentationsGL.EulerProductAnalysis
